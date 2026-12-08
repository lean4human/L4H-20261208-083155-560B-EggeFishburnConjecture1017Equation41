import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Set.Card

/- The predicates below follow TrureTuring's FishburnDefs and NonnestingDefs
   (Apache-2.0), at 83f09341cbb0bcc9a12ebf34cc5329ef751faf20. -/

/-- Forbid an adjacent ascent followed later by the predecessor in value of its
first entry. List positions start at zero. -/
def EggeFishburnEquation41.isFishburn (p : List ℕ) : Prop :=
  ∀ i j, i + 1 < j → j < p.length →
    ¬ (p.getD i 0 = p.getD j 0 + 1 ∧ p.getD j 0 + 1 < p.getD (i + 1) 0)

/-- Replace the ranks of the classical pattern by strictly increasing values
and require the resulting list to be a subsequence of the permutation. -/
def EggeFishburnEquation41.occurs (pattern p : List ℕ) : Prop :=
  let ranks := pattern.foldr max 0
  ∃ value : ℕ → ℕ,
    (∀ r, 1 ≤ r → r < ranks → value r < value (r + 1)) ∧
    (∀ r, 1 ≤ r → r ≤ ranks → value r ∈ p) ∧
    (pattern.map value).Sublist p

/-- Fishburn permutations of 1 through n avoiding each listed classical pattern. -/
def EggeFishburnEquation41.avoiders (n : ℕ) (patterns : List (List ℕ)) : Set (List ℕ) :=
  {p | p.Perm (List.range' 1 n) ∧ EggeFishburnEquation41.isFishburn p ∧
    ∀ pattern ∈ patterns, ¬ EggeFishburnEquation41.occurs pattern p}

/-- Egge, arXiv:2208.01484v1, Conjecture 10.17, equation (41).
The Fibonacci sequence starts at F₀ = F₁ = 1, so Fₙ is Nat.fib (n + 1). -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 4 ≤ n →
    (EggeFishburnEquation41.avoiders n [[3, 2, 1], [1, 4, 2, 3], [3, 1, 2, 4]]).ncard =
      Nat.fib (n + 1) + 2
