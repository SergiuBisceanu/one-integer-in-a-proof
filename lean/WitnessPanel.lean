import Mathlib.Algebra.BigOperators.Group.List.Defs
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Prime.Defs

/-! Witness disagreement on every subset of the first ten primes.

The public count refers to the actual least prime factor. Its proof replaces
the computation of a possibly large least prime factor by a bounded test for
equality with the proposed Goldbach witness. All numerical steps are checked
by kernel reduction.
-/

namespace WitnessPanel

def primes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]
def inputs : List (List ℕ) := primes.sublists

/-- On this panel 257 is never present, so one of the first four Fermat
primes is always absent. -/
def goldbach (A : List ℕ) : ℕ :=
  if 3 ∉ A then 3 else if 5 ∉ A then 5 else if 17 ∉ A then 17 else 257

def euclid (A : List ℕ) : ℕ := Nat.minFac (A.prod + 1)

private theorem goldbach_ge_two (A : List ℕ) : 2 ≤ goldbach A := by
  unfold goldbach
  repeat' split
  all_goals decide

/-- Only divisors smaller than the proposed answer are tested. -/
private def leastFactorIs (n q : ℕ) : Bool :=
  (n % q == 0) && (List.range q).all (fun d => decide (d < 2 ∨ n % d ≠ 0))

private theorem leastFactorIs_correct (n q : ℕ) (hq : 2 ≤ q) :
    leastFactorIs n q = (Nat.minFac n == q) := by
  rw [Bool.eq_iff_iff]
  simp only [leastFactorIs, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, ← Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨hd, hsmall⟩
    have hn : n ≠ 1 := fun h => by
      subst n
      have h := Nat.le_of_dvd Nat.zero_lt_one hd
      omega
    apply Nat.le_antisymm (Nat.minFac_le_of_dvd hq hd)
    by_contra! h
    rcases hsmall _ h with low | nodvd
    · have htwo := (Nat.minFac_prime hn).two_le
      omega
    · exact nodvd (Nat.dvd_iff_mod_eq_zero.mp (Nat.minFac_dvd n))
  · rintro rfl
    refine ⟨Nat.minFac_dvd n, ?_⟩
    intro d hlt
    by_cases h : d < 2
    · exact Or.inl h
    · exact Or.inr (fun hd => (not_le_of_gt hlt)
        (Nat.minFac_le_of_dvd (by omega) (Nat.dvd_iff_mod_eq_zero.mpr hd)))

set_option maxRecDepth 10000 in
theorem panel_size : inputs.length = 1024 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem mismatch_count :
    (inputs.filter (fun A => euclid A != goldbach A)).length = 860 := by
  have h (A : List ℕ) : (euclid A != goldbach A) = !leastFactorIs (A.prod + 1) (goldbach A) := by
    rw [leastFactorIs_correct _ _ (goldbach_ge_two A)]
    rfl
  simp only [h]
  decide

end WitnessPanel
