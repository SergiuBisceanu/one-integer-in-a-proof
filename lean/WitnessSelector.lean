import Mathlib

/-! A bounded progression step realizing a prescribed least prime factor.
All definitions are executable. The specification holds for every positive modulus. -/

namespace WitnessSelector

/-- Product of all primes strictly below the proposed answer. -/
def smallerPrimeProduct (q : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range q).filter Nat.Prime, p

/-- The residue solving `P * smallerPrimeProduct q * t = -1` modulo `q`. -/
def multiplier (P q : ℕ) : ℕ :=
  (-(((P * smallerPrimeProduct q : ℕ) : ZMod q)⁻¹)).val

/-- A positive step with the prescribed output whenever `q` is a prime not dividing `P`. -/
def step (P q : ℕ) : ℕ := smallerPrimeProduct q * multiplier P q

private theorem product_pos (q : ℕ) : 0 < smallerPrimeProduct q := by
  apply Finset.prod_pos
  intro p hp
  exact (Finset.mem_filter.mp hp).2.pos

private theorem not_dvd_product {q : ℕ} (hq : q.Prime) : ¬ q ∣ smallerPrimeProduct q := by
  apply hq.prime.not_dvd_finset_prod
  intro p hp hd
  obtain ⟨hl, hprime⟩ := Finset.mem_filter.mp hp
  exact (Nat.not_le_of_lt (Finset.mem_range.mp hl)) (Nat.le_of_dvd hprime.pos hd)

private theorem dvd_product {p q : ℕ} (hp : p.Prime) (hlt : p < q) :
    p ∣ smallerPrimeProduct q := by
  exact Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hp⟩)

theorem step_spec {P q : ℕ} (hP : 0 < P) (hq : q.Prime) (hmiss : ¬q ∣ P) :
    0 < step P q ∧ step P q ≤ (q - 1) * smallerPrimeProduct q ∧
      (1 + step P q * P).minFac = q := by
  letI : Fact q.Prime := ⟨hq⟩
  let a : ZMod q := ↑(P * smallerPrimeProduct q)
  have ha : a ≠ 0 := by
    intro hz
    rcases hq.dvd_mul.mp ((ZMod.natCast_eq_zero_iff _ _).mp hz) with h | h
    · exact hmiss h
    · exact not_dvd_product hq h
  have ht : 0 < multiplier P q := by
    change 0 < (-a⁻¹).val
    exact Nat.pos_of_ne_zero (fun hz => (neg_ne_zero.mpr (inv_ne_zero ha))
      ((ZMod.val_eq_zero _).mp hz))
  have hlt : multiplier P q < q := (-a⁻¹).val_lt
  have hstep : 0 < step P q := Nat.mul_pos (product_pos q) ht
  have hbound : step P q ≤ (q - 1) * smallerPrimeProduct q := by
    rw [step, Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (by omega)
  have hdvd : q ∣ 1 + step P q * P := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [show 1 + step P q * P = 1 + (P * smallerPrimeProduct q) * multiplier P q by
      unfold step; ring]
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul]
    change 1 + a * ((-a⁻¹).val : ZMod q) = 0
    rw [ZMod.natCast_zmod_val, mul_neg, mul_inv_cancel₀ ha, add_neg_cancel]
  let n := 1 + step P q * P
  have hn : n ≠ 1 := by
    have := Nat.mul_pos hstep hP
    dsimp [n]; omega
  have hmin := Nat.minFac_prime hn
  refine ⟨hstep, hbound, le_antisymm (Nat.minFac_le_of_dvd hq.two_le hdvd) ?_⟩
  change q ≤ n.minFac
  by_contra! hsmall
  have hprod := dvd_product hmin hsmall
  have hterm : n.minFac ∣ step P q * P :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hprod _) _
  exact hmin.not_dvd_one ((Nat.dvd_add_left hterm).mp (Nat.minFac_dvd n))

/-- Uniform realization of a selector on positive product encodings. -/
theorem realizes_selector (f : ℕ → ℕ)
    (hf : ∀ P, 0 < P → (f P).Prime ∧ ¬f P ∣ P) (P : ℕ) (hP : 0 < P) :
    (1 + step P (f P) * P).minFac = f P :=
  (step_spec hP (hf P hP).1 (hf P hP).2).2.2

/-- A supplied selector on finite sets can be implemented using the modulus alone. -/
def selectorStep (f : Finset ℕ → ℕ) (P : ℕ) : ℕ :=
  step P (f P.primeFactors)

theorem selectorStep_spec (f : Finset ℕ → ℕ) (A : Finset ℕ)
    (hA : ∀ p ∈ A, p.Prime) (hq : (f A).Prime) (hmiss : f A ∉ A) :
    let P := ∏ p ∈ A, p
    0 < selectorStep f P ∧ selectorStep f P ≤ (f A - 1) * smallerPrimeProduct (f A) ∧
      (1 + selectorStep f P * P).minFac = f A := by
  let P := ∏ p ∈ A, p
  have hP : 0 < P := Finset.prod_pos fun p hp => (hA p hp).pos
  have hdecode : P.primeFactors = A := Nat.primeFactors_prod hA
  have hn : ¬ f A ∣ P := by
    intro hd
    have hmem : f A ∈ P.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hd, hP.ne'⟩
    exact hmiss (hdecode ▸ hmem)
  change 0 < selectorStep f P ∧ selectorStep f P ≤ (f A - 1) * smallerPrimeProduct (f A) ∧
    (1 + selectorStep f P * P).minFac = f A
  have he : selectorStep f P = step P (f A) := by
    unfold selectorStep
    rw [hdecode]
  rw [he]
  exact step_spec hP hq hn

/-- Conversely, every positive step returns a prime outside the input. -/
theorem witness_misses_input (A : Finset ℕ) (hA : ∀ p ∈ A, p.Prime) {k : ℕ} (hk : 0 < k) :
    let P := ∏ p ∈ A, p
    (1 + k * P).minFac.Prime ∧ (1 + k * P).minFac ∉ A := by
  let P := ∏ p ∈ A, p
  have hP : 0 < P := Finset.prod_pos fun p hp => (hA p hp).pos
  have hN : 1 + k * P ≠ 1 := by have := Nat.mul_pos hk hP; omega
  have hp := Nat.minFac_prime hN
  refine ⟨hp, ?_⟩
  intro hin
  have hd : (1 + k * P).minFac ∣ P := Finset.dvd_prod_of_mem id hin
  exact hp.not_dvd_one ((Nat.dvd_add_left (dvd_mul_of_dvd_right hd k)).mp (Nat.minFac_dvd _))

end WitnessSelector
