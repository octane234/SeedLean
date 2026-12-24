import Lean
-- Positive control for Lean; SeedLean intentionally rejects the analogous
-- explicit proof term because it has no proof-irrelevance conversion rule.
theorem leanOnlyIrrelevance (P : Prop) (h g : P) (F : P → Prop) (k : F h) : F g := k
