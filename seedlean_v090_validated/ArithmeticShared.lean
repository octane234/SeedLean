import Lean
open Lean Elab Command
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false

-- Compare core expressions; binder names and source metadata are nonsemantic.
-- Binder annotations, universe levels, constant names and proof bodies are checked.
private def slSame : Nat → Expr → Expr → Bool
  | 0, _, _ => false
  | Nat.succ f, .mdata _ a, b => slSame f a b
  | Nat.succ f, a, .mdata _ b => slSame f a b
  | Nat.succ _, .bvar a, .bvar b => a == b
  | Nat.succ _, .sort a, .sort b => a == b
  | Nat.succ _, .const a u, .const b v => a == b && u == v
  | Nat.succ f, .app a b, .app c d => slSame f a c && slSame f b d
  | Nat.succ f, .lam _ a b i, .lam _ c d j => i == j && slSame f a c && slSame f b d
  | Nat.succ f, .forallE _ a b i, .forallE _ c d j => i == j && slSame f a c && slSame f b d
  | _, _, _ => false

-- Lean 4.36.0: use the synchronous, checked kernel environment API.
-- No provisional elaborator declarations or error-recovery axioms are involved.
private def slAudit (env : Kernel.Environment) (n : Name) (isThm : Bool) (t v : Expr) : CommandElabM Unit := do
  let some ci := env.find? n | throwError m!"missing bridge declaration: {n}"
  if !ci.levelParams.isEmpty || !slSame 512 ci.type t then
    throwError m!"bridge statement mismatch: {n}"
  match ci with
  | .thmInfo x =>
    if !isThm || !slSame 512 x.value v then throwError m!"bridge theorem body mismatch: {n}"
  | .defnInfo x =>
    if isThm || !slSame 512 x.value v then throwError m!"bridge definition body mismatch: {n}"
  | _ => throwError m!"bridge declaration kind mismatch: {n}"

private def slAdmit (env : Kernel.Environment) (n : Name) (isThm : Bool) (t v : Expr) : CommandElabM Kernel.Environment := do
  let decl : Declaration := if isThm then
    .thmDecl { name := n, levelParams := [], type := t, value := v, all := [n] }
  else
    .defnDecl { name := n, levelParams := [], type := t, value := v, hints := .abbrev, safety := .safe, all := [n] }
  let opts ← getOptions
  match env.addDeclCore (Core.getMaxHeartbeats opts).toUSize 4096 decl none with
  | .ok next =>
    slAudit next n isThm t v
    logInfo m!"RAW AUDIT OK: {n}"
    pure next
  | .error ex =>
    throwError m!"RAW KERNEL FAILED at {n}: {ex.toMessageData opts}"

private def slNegative (env : Kernel.Environment) : CommandElabM Unit := do
  let n := `SeedLean06.bad_control
  if (env.find? n).isSome then throwError "negative control name already present"
  let bad : Declaration := .defnDecl { name := n, levelParams := [], type := .const `Nat [], value := .sort .zero, hints := .abbrev, safety := .safe, all := [n] }
  let opts ← getOptions
  match env.addDeclCore (Core.getMaxHeartbeats opts).toUSize 4096 bad none with
  | .ok _ => throwError "invalid negative control was admitted"
  | .error (.declTypeMismatch _ _ _) => logInfo "RAW NEGATIVE CONTROL REJECTED: declaration type mismatch"
  | .error ex => throwError m!"unexpected negative control failure: {ex.toMessageData opts}"

private inductive SLNode where
  | s (u : Nat)
  | v (i : Nat)
  | c (n : Name) (us : List Nat)
  | a (f x : Nat)
  | l (t v : Nat)
  | p (t v : Nat)

private def slLevel : Nat → Level
  | 0 => .zero
  | Nat.succ u => .succ (slLevel u)

private def slGet (es : Array Expr) (i : Nat) : CommandElabM Expr := do
  match es[i]? with
  | some e => pure e
  | none => throwError "invalid shared expression index"

private def slBuild (input : Array Expr) (rows : Array SLNode) : CommandElabM (Array Expr) := do
  let mut es := input
  for row in rows do
    let e : Expr ← match row with
      | .s u => pure (Expr.sort (slLevel u))
      | .v i => pure (Expr.bvar i)
      | .c n us => pure (Expr.const n (us.map slLevel))
      | .a i j => do
        let f ← slGet es i
        let x ← slGet es j
        pure (Expr.app f x)
      | .l i j => do
        let t ← slGet es i
        let v ← slGet es j
        pure (Expr.lam `x t v .default)
      | .p i j => do
        let t ← slGet es i
        let v ← slGet es j
        pure (Expr.forallE `x t v .default)
    es := es.push e
  pure es

private def slAdmitRows (input : Kernel.Environment) (es : Array Expr)
    (rows : Array (Name × Bool × Nat × Nat)) : CommandElabM Kernel.Environment := do
  let mut env := input
  for (n, isThm, i, j) in rows do
    let t ← slGet es i
    let v ← slGet es j
    env ← slAdmit env n isThm t v
  pure env

private def slNodes0 : Array SLNode := #[
  .s 0,
  .v 0,
  .p 0 1,
  .p 0 0,
  .p 0 3,
  .v 2,
  .p 5 5,
  .p 5 6,
  .v 1,
  .p 7 8,
  .p 0 9,
  .l 0 10,
  .l 0 11,
  .p 5 8,
  .p 6 5,
  .p 13 14,
  .p 0 15,
  .l 0 16,
  .l 0 17,
  .s 1,
  .p 8 0,
  .p 1 20,
  .p 19 21,
  .p 5 0,
  .a 1 5,
  .a 8 5,
  .p 24 25,
  .p 23 26,
  .l 8 27,
  .l 1 28,
  .l 19 29,
  .p 1 8,
  .p 19 31,
  .l 1 1,
  .l 19 33,
  .p 0 31,
  .l 0 33,
  .p 8 8,
  .p 37 6,
  .p 0 38,
  .p 0 39,
  .a 8 1,
  .l 5 41,
  .l 37 42,
  .l 0 43,
  .l 0 44,
  .c `SeedLean06.d_416e64 [],
  .v 3,
  .a 46 47,
  .a 48 5,
  .p 8 49,
  .p 8 50,
  .p 0 51,
  .p 0 52,
  .v 4,
  .p 54 5,
  .p 54 55,
  .a 1 47,
  .a 57 5,
  .l 56 58,
  .l 0 59,
  .l 8 60,
  .l 8 61,
  .l 0 62
]

private def slNodes1 : Array SLNode := #[
  .l 0 63,
  .a 46 8,
  .a 65 1,
  .p 66 5,
  .p 0 67,
  .p 0 68,
  .l 5 8,
  .l 5 70,
  .a 24 71,
  .l 66 72,
  .l 0 73,
  .l 0 74,
  .p 66 8,
  .p 0 76,
  .p 0 77,
  .a 1 8,
  .l 5 1,
  .l 5 80,
  .a 79 81,
  .l 66 82,
  .l 0 83,
  .l 0 84,
  .a 65 5,
  .p 66 86,
  .p 0 87,
  .p 0 88,
  .c `SeedLean06.d_616e645f696e74726f [],
  .a 90 8,
  .a 91 5,
  .c `SeedLean06.d_616e645f7269676874 [],
  .a 93 5,
  .a 94 8,
  .a 95 1,
  .a 92 96,
  .c `SeedLean06.d_616e645f6c656674 [],
  .a 98 5,
  .a 99 8,
  .a 100 1,
  .a 97 101,
  .l 66 102,
  .l 0 103,
  .l 0 104,
  .c `SeedLean06.d_4f72 [],
  .a 106 5,
  .a 107 8,
  .p 8 108,
  .p 0 109,
  .p 0 110,
  .p 47 8,
  .p 47 5,
  .a 8 47,
  .l 113 114,
  .l 112 115,
  .l 0 116,
  .l 8 117,
  .l 0 118,
  .l 0 119,
  .c `SeedLean06.d_46616c7365 [],
  .p 121 8,
  .p 0 122,
  .l 121 79,
  .l 0 124,
  .c `SeedLean06.d_4571 [],
  .a 126 8
]

private def slNodes2 : Array SLNode := #[
  .a 127 1,
  .a 128 1,
  .p 1 129,
  .p 19 130,
  .l 79 1,
  .l 20 132,
  .l 1 133,
  .l 19 134,
  .a 126 5,
  .a 136 8,
  .a 137 1,
  .a 126 47,
  .a 139 8,
  .a 140 5,
  .p 138 141,
  .p 8 142,
  .p 1 143,
  .p 19 144,
  .a 126 54,
  .a 146 1,
  .a 147 47,
  .l 47 148,
  .a 1 149,
  .c `SeedLean06.d_65715f7265666c [],
  .a 151 47,
  .a 152 5,
  .a 150 153,
  .l 138 154,
  .l 8 155,
  .l 1 156,
  .l 19 157,
  .a 139 5,
  .a 159 8,
  .a 146 5,
  .a 161 8,
  .v 5,
  .a 126 163,
  .a 164 54,
  .a 165 5,
  .p 162 166,
  .p 160 167,
  .p 5 168,
  .p 8 169,
  .p 1 170,
  .p 19 171,
  .v 6,
  .a 126 173,
  .a 174 163,
  .a 175 1,
  .l 163 176,
  .a 1 177,
  .a 178 8,
  .l 162 179,
  .l 160 180,
  .l 5 181,
  .l 8 182,
  .l 1 183,
  .l 19 184,
  .c `SeedLean06.d_6964 [],
  .a 186 8,
  .a 187 1,
  .a 127 188,
  .a 189 1,
  .p 1 190
]

private def slNodes3 : Array SLNode := #[
  .p 19 191,
  .a 151 8,
  .a 193 1,
  .l 1 194,
  .l 19 195,
  .c `Nat [],
  .c `Nat.succ [],
  .c `Nat.zero [],
  .a 198 199,
  .c `SeedLean06.d_6f6e65 [],
  .a 198 201,
  .p 197 197,
  .p 197 203,
  .c `Nat.rec [1],
  .l 197 197,
  .a 205 206,
  .a 207 8,
  .a 198 1,
  .l 197 209,
  .l 197 210,
  .a 208 211,
  .a 212 1,
  .l 197 213,
  .l 197 214,
  .a 207 199,
  .c `SeedLean06.d_616464 [],
  .a 217 1,
  .a 218 47,
  .l 197 219,
  .l 197 220,
  .a 216 221,
  .a 222 1,
  .l 197 223,
  .l 197 224,
  .l 197 8,
  .l 197 226,
  .a 216 227,
  .a 228 1,
  .l 197 229,
  .p 197 0,
  .l 197 0,
  .a 205 232,
  .a 233 35,
  .l 0 121,
  .l 197 235,
  .a 234 236,
  .a 237 1,
  .l 197 238,
  .a 126 197,
  .a 240 8,
  .a 241 1,
  .a 47 5,
  .a 240 243,
  .a 47 8,
  .a 244 245,
  .p 242 246,
  .p 197 247,
  .p 197 248,
  .p 203 249,
  .a 54 47,
  .a 240 251,
  .a 54 1,
  .a 252 253,
  .l 197 254
]

private def slNodes4 : Array SLNode := #[
  .a 1 255,
  .a 151 197,
  .a 257 243,
  .a 256 258,
  .l 242 259,
  .l 197 260,
  .l 197 261,
  .l 203 262,
  .a 240 199,
  .a 264 209,
  .p 265 121,
  .p 197 266,
  .c `SeedLean06.d_49735a65726f [],
  .a 1 268,
  .a 269 36,
  .l 265 270,
  .l 197 271,
  .a 198 8,
  .a 240 273,
  .a 274 209,
  .a 240 5,
  .a 276 8,
  .p 275 277,
  .p 197 278,
  .p 197 279,
  .c `SeedLean06.d_6e61745f636f6e6772 [],
  .c `SeedLean06.d_70726564 [],
  .a 281 282,
  .a 198 5,
  .a 283 284,
  .a 285 273,
  .a 286 1,
  .l 275 287,
  .l 197 288,
  .l 197 289,
  .a 218 199,
  .a 240 291,
  .a 292 1,
  .p 197 293,
  .a 257 1,
  .l 197 295,
  .a 217 8,
  .a 297 209,
  .a 240 298,
  .a 297 1,
  .a 198 300,
  .a 299 301,
  .p 197 302,
  .p 197 303,
  .a 257 301,
  .l 197 305,
  .l 197 306,
  .a 217 199,
  .a 308 1,
  .a 240 309,
  .a 310 1,
  .p 197 311,
  .c `Nat.rec [0],
  .l 197 311,
  .a 313 314,
  .a 257 199,
  .a 315 316,
  .a 281 198,
  .a 308 8
]

private def slNodes5 : Array SLNode := #[
  .a 318 319,
  .a 320 8,
  .a 321 1,
  .l 311 322,
  .l 197 323,
  .a 317 324,
  .a 325 1,
  .l 197 326,
  .a 217 273,
  .a 328 1,
  .a 240 329,
  .a 330 301,
  .p 197 331,
  .p 197 332,
  .a 217 284,
  .a 334 1,
  .a 240 335,
  .a 217 5,
  .a 337 1,
  .a 198 338,
  .a 336 339,
  .l 197 340,
  .a 313 341,
  .a 257 273,
  .a 342 343,
  .a 198 47,
  .a 217 345,
  .a 346 8,
  .a 318 347,
  .a 217 47,
  .a 349 8,
  .a 198 350,
  .a 348 351,
  .a 352 1,
  .l 340 353,
  .l 197 354,
  .a 344 355,
  .a 356 1,
  .l 197 357,
  .l 197 358,
  .a 240 300,
  .a 218 8,
  .a 360 361,
  .p 197 362,
  .p 197 363,
  .a 240 338,
  .a 218 5,
  .a 365 366,
  .l 197 367,
  .a 313 368,
  .c `SeedLean06.d_65715f73796d6d [],
  .a 370 197,
  .a 371 319,
  .a 372 8,
  .c `SeedLean06.d_7a65726f5f616464 [],
  .a 374 8,
  .a 373 375,
  .a 369 376,
  .c `SeedLean06.d_65715f7472616e73 [],
  .a 378 197,
  .a 379 351,
  .a 297 47,
  .a 198 381,
  .a 380 382
]

private def slNodes6 : Array SLNode := #[
  .a 328 47,
  .a 383 384,
  .a 318 350,
  .a 386 381,
  .a 387 1,
  .a 385 388,
  .a 371 384,
  .a 390 382,
  .c `SeedLean06.d_737563635f616464 [],
  .a 392 8,
  .a 393 47,
  .a 391 394,
  .a 389 395,
  .l 367 396,
  .l 197 397,
  .a 377 398,
  .a 399 1,
  .l 197 400,
  .l 197 401,
  .a 337 8,
  .a 217 403,
  .a 404 1,
  .a 240 405,
  .a 337 300,
  .a 406 407,
  .p 197 408,
  .p 197 409,
  .p 197 410,
  .a 349 5,
  .a 217 412,
  .a 413 1,
  .a 240 414,
  .a 349 338,
  .a 415 416,
  .l 197 417,
  .a 313 418,
  .a 257 403,
  .a 419 420,
  .a 217 54,
  .a 422 47,
  .a 217 423,
  .a 424 8,
  .a 318 425,
  .a 422 350,
  .a 426 427,
  .a 428 1,
  .l 417 429,
  .l 197 430,
  .a 421 431,
  .a 432 1,
  .l 197 433,
  .l 197 434,
  .l 197 435,
  .c `SeedLean06.d_6d756c [],
  .a 437 1,
  .a 438 199,
  .a 240 439,
  .a 440 199,
  .p 197 441,
  .l 197 316,
  .a 437 8,
  .a 444 209,
  .a 240 445,
  .a 444 1
]

private def slNodes7 : Array SLNode := #[
  .a 217 447,
  .a 448 8,
  .a 446 449,
  .p 197 450,
  .p 197 451,
  .a 257 449,
  .l 197 453,
  .l 197 454,
  .a 437 199,
  .a 456 1,
  .a 240 457,
  .a 458 199,
  .p 197 459,
  .l 197 459,
  .a 313 461,
  .a 462 316,
  .l 459 1,
  .l 197 464,
  .a 463 465,
  .a 466 1,
  .l 197 467,
  .a 438 201,
  .a 240 469,
  .a 470 1,
  .p 197 471,
  .a 374 1,
  .l 197 473,
  .a 437 201,
  .a 475 1,
  .a 240 476,
  .a 477 1,
  .p 197 478,
  .l 197 478,
  .a 313 480,
  .a 481 316,
  .a 475 8,
  .a 318 483,
  .a 484 8,
  .a 485 1,
  .l 478 486,
  .l 197 487,
  .a 482 488,
  .a 489 1,
  .l 197 490,
  .c `SeedLean06.d_74776f [],
  .a 217 492,
  .a 493 492,
  .a 240 494,
  .a 198 200,
  .a 198 496,
  .a 198 497,
  .a 495 498,
  .a 257 498,
  .a 437 492,
  .a 501 492,
  .a 240 502,
  .a 503 498,
  .a 216 211,
  .a 505 1,
  .l 197 506,
  .c `SeedLean06.d_646570656e64656e745f6964656e74697479 [],
  .a 508 1,
  .a 240 509,
  .a 510 1
]

private def slNodes8 : Array SLNode := #[
  .p 197 511,
  .l 197 511,
  .a 313 513,
  .a 514 316,
  .a 508 8,
  .a 318 516,
  .a 517 8,
  .a 518 1,
  .l 511 519,
  .l 197 520,
  .a 515 521,
  .a 522 1,
  .l 197 523,
  .p 197 19,
  .c `Nat.rec [2],
  .l 197 19,
  .a 526 527,
  .a 528 197,
  .l 19 203,
  .l 197 530,
  .a 529 531,
  .a 532 1,
  .l 197 533,
  .c `SeedLean06.d_4e617446616d696c79 [],
  .a 535 1,
  .p 197 536,
  .a 205 535,
  .a 538 199,
  .l 197 1,
  .l 536 540,
  .l 197 541,
  .a 539 542,
  .a 543 1,
  .l 197 544,
  .c `SeedLean06.d_66616d696c795f7769746e657373 [],
  .a 546 199,
  .a 240 547,
  .a 548 199,
  .a 546 273,
  .a 550 1,
  .a 240 551,
  .a 552 1,
  .p 197 553,
  .p 197 554,
  .l 197 296
]

private def slDecls0 : Array (Name × Bool × Nat × Nat) := #[
  (`SeedLean06.d_46616c7365, false, 0, 2),
  (`SeedLean06.d_416e64, false, 4, 12),
  (`SeedLean06.d_4f72, false, 4, 18),
  (`SeedLean06.d_4571, false, 22, 30),
  (`SeedLean06.d_6964, false, 32, 34),
  (`SeedLean06.d_6964656e74697479, true, 35, 36),
  (`SeedLean06.d_6d6f6475735f706f6e656e73, true, 40, 45),
  (`SeedLean06.d_616e645f696e74726f, true, 53, 64),
  (`SeedLean06.d_616e645f6c656674, true, 69, 75),
  (`SeedLean06.d_616e645f7269676874, true, 78, 85),
  (`SeedLean06.d_616e645f73776170, true, 89, 105),
  (`SeedLean06.d_6f725f6c656674, true, 111, 120),
  (`SeedLean06.d_65785f66616c736f, true, 123, 125),
  (`SeedLean06.d_65715f7265666c, true, 131, 135),
  (`SeedLean06.d_65715f73796d6d, true, 145, 158),
  (`SeedLean06.d_65715f7472616e73, true, 172, 185),
  (`SeedLean06.d_69645f6571, true, 192, 196),
  (`SeedLean06.d_6f6e65, false, 197, 200),
  (`SeedLean06.d_74776f, false, 197, 202),
  (`SeedLean06.d_616464, false, 204, 215),
  (`SeedLean06.d_6d756c, false, 204, 225),
  (`SeedLean06.d_70726564, false, 203, 230),
  (`SeedLean06.d_49735a65726f, false, 231, 239),
  (`SeedLean06.d_6e61745f636f6e6772, true, 250, 263),
  (`SeedLean06.d_7a65726f5f6e655f73756363, true, 267, 272),
  (`SeedLean06.d_737563635f696e6a656374697665, true, 280, 290),
  (`SeedLean06.d_6164645f7a65726f, true, 294, 296),
  (`SeedLean06.d_6164645f73756363, true, 304, 307),
  (`SeedLean06.d_7a65726f5f616464, true, 312, 327),
  (`SeedLean06.d_737563635f616464, true, 333, 359),
  (`SeedLean06.d_6164645f636f6d6d, true, 364, 402),
  (`SeedLean06.d_6164645f6173736f63, true, 411, 436),
  (`SeedLean06.d_6d756c5f7a65726f, true, 442, 443),
  (`SeedLean06.d_6d756c5f73756363, true, 452, 455),
  (`SeedLean06.d_7a65726f5f6d756c, true, 460, 468),
  (`SeedLean06.d_6d756c5f6f6e65, true, 472, 474),
  (`SeedLean06.d_6f6e655f6d756c, true, 479, 491),
  (`SeedLean06.d_74776f5f706c75735f74776f, true, 499, 500),
  (`SeedLean06.d_74776f5f74696d65735f74776f, true, 504, 500),
  (`SeedLean06.d_646570656e64656e745f6964656e74697479, false, 203, 507),
  (`SeedLean06.d_646570656e64656e745f6964656e746974795f636f7272656374, true, 512, 524),
  (`SeedLean06.d_4e617446616d696c79, false, 525, 534),
  (`SeedLean06.d_66616d696c795f7769746e657373, false, 537, 545),
  (`SeedLean06.d_66616d696c795f7a65726f, true, 549, 316),
  (`SeedLean06.d_66616d696c795f73756363, true, 555, 556)
]

run_cmd do
  let mut kenv := (← getEnv).toKernelEnv
  slNegative kenv
  let positiveEnv ← slAdmit kenv `SeedLean06.good_control false (.const `Nat []) (.const `Nat.zero [])
  if (positiveEnv.find? `SeedLean06.good_control).isNone then throwError "positive control missing"
  logInfo "RAW POSITIVE CONTROL ACCEPTED"
  let mut es : Array Expr := #[]
  es ← slBuild es slNodes0
  es ← slBuild es slNodes1
  es ← slBuild es slNodes2
  es ← slBuild es slNodes3
  es ← slBuild es slNodes4
  es ← slBuild es slNodes5
  es ← slBuild es slNodes6
  es ← slBuild es slNodes7
  es ← slBuild es slNodes8
  if es.size != 557 then throwError "shared dictionary size mismatch"
  kenv ← slAdmitRows kenv es slDecls0
  logInfo "SEEDLEAN061_DIRECT_AUDIT_COMPLETE 1f5cc22cd61467bdb1697c602e419fe9a5ac764c2b357ac15a11e4a47aafa541"
