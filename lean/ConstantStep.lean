import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic

/-! A constant multiplier realizes a finite panel of prescribed least prime factors
exactly when the required and forbidden input residues at each prime are compatible. -/

namespace ProofDistances

open scoped BigOperators

private theorem dvd_progression_iff (p k a : ℕ) :
    p ∣ 1 + k * a ↔ 1 + (k : ZMod p) * (a : ZMod p) = 0 := by
  simpa using (ZMod.natCast_eq_zero_iff (1 + k * a) p).symm

/-- After one row hits a prime, precisely the rows with that input residue hit it. -/
private theorem same_residue_iff_dvd {p k a b : ℕ} (hp : p.Prime)
    (ha : p ∣ 1 + k * a) :
    a % p = b % p ↔ p ∣ 1 + k * b := by
  letI : Fact p.Prime := ⟨hp⟩
  have ha' := (dvd_progression_iff p k a).mp ha
  have hk : (k : ZMod p) ≠ 0 := by
    intro hk
    simp [hk] at ha'
  rw [← ZMod.natCast_eq_natCast_iff', dvd_progression_iff]
  constructor
  · intro hab
    simpa [← hab] using ha'
  · intro hb
    apply mul_left_cancel₀ hk
    exact add_left_cancel (ha'.trans hb.symm)

/-- Product of the primes up to and including the largest requested answer. -/
def panelPrimorial {ι : Type*} [Fintype ι] (q : ι → ℕ) : ℕ :=
  ∏ p ∈ (Finset.range (Finset.univ.sup q + 1)).filter Nat.Prime, p

/-- A common positive multiplier can be chosen below the panel primorial. -/
theorem exists_constantStep_bounded {ι : Type*} [Fintype ι] [Nonempty ι]
    (P q : ι → ℕ) (hP : ∀ i, 0 < P i) (hq : ∀ i, (q i).Prime)
    (hmiss : ∀ i, ¬ q i ∣ P i)
    (hco : ∀ i j, q i ≤ q j → (P i % q i = P j % q i ↔ q i = q j)) :
    ∃ k : ℕ, 0 < k ∧ k < panelPrimorial q ∧ ∀ i, (1 + k * P i).minFac = q i := by
  classical
  let primes := (Finset.range (Finset.univ.sup q + 1)).filter Nat.Prime
  have prime_of_mem {p} (hp : p ∈ primes) := (Finset.mem_filter.mp hp).2
  have mem_of_le {p} (hp : p.Prime) (j : ι) (h : p ≤ q j) : p ∈ primes := by
    have hj : q j ≤ Finset.univ.sup q := Finset.le_sup (Finset.mem_univ j)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩
  let residue (p : ℕ) : ℕ :=
    if h : ∃ i, q i = p then (-(P (Classical.choose h) : ZMod p)⁻¹).val else 0
  have hn : ∀ p ∈ primes, id p ≠ 0 := fun p hp => (prime_of_mem hp).ne_zero
  have hpair : Set.Pairwise (primes : Set ℕ) (Function.onFun Nat.Coprime id) :=
    fun p hp r hr hne => (Nat.coprime_primes (prime_of_mem hp) (prime_of_mem hr)).mpr hne
  let sol := Nat.chineseRemainderOfFinset residue id primes hn hpair
  let k := sol.val
  have hkmod {p} (hp : p ∈ primes) : (k : ZMod p) = (residue p : ZMod p) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (sol.property p hp)
  have hits (p : ℕ) (hp : p.Prime) (j : ι) (hle : p ≤ q j) :
      p ∣ 1 + k * P j ↔ p = q j := by
    letI : Fact p.Prime := ⟨hp⟩
    have hk := hkmod (mem_of_le hp j hle)
    by_cases h : ∃ i, q i = p
    · let i := Classical.choose h
      have hi : q i = p := Classical.choose_spec h
      have hPi : (P i : ZMod p) ≠ 0 := by
        intro hz
        exact hmiss i (hi ▸ (ZMod.natCast_eq_zero_iff _ _).mp hz)
      have hroot : p ∣ 1 + k * P i := by
        rw [dvd_progression_iff, hk]
        simp only [residue, dif_pos h, ZMod.natCast_zmod_val]
        change 1 + -(P i : ZMod p)⁻¹ * (P i : ZMod p) = 0
        simp [hPi]
      exact (same_residue_iff_dvd hp hroot).symm.trans (by
        simpa [hi] using hco i j (hi ▸ hle))
    · have hne : p ≠ q j := fun he => h ⟨j, he.symm⟩
      rw [dvd_progression_iff, hk]
      simp [residue, h, hne]
  have target (j : ι) : q j ∣ 1 + k * P j := (hits _ (hq j) j le_rfl).mpr rfl
  have hkpos : 0 < k := by
    obtain ⟨j⟩ := ‹Nonempty ι›
    by_contra! hz
    have hkzero : k = 0 := by omega
    exact (hq j).not_dvd_one (by simpa [hkzero] using target j)
  refine ⟨k, hkpos, Nat.chineseRemainderOfFinset_lt_prod residue id hn hpair, ?_⟩
  intro j
  have hpos := Nat.mul_pos hkpos (hP j)
  have hmin := Nat.minFac_prime (show 1 + k * P j ≠ 1 by omega)
  have hle := Nat.minFac_le_of_dvd (hq j).two_le (target j)
  exact (hits _ hmin j hle).mp (Nat.minFac_dvd _)

/-- Finite-panel criterion for prescribing the outputs of a single constant step.
Equality of input residues at a requested prime is required exactly on its
own output class, among rows whose requested primes are at least that large. -/
theorem exists_constantStep_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    (P q : ι → ℕ) (hP : ∀ i, 0 < P i) (hq : ∀ i, (q i).Prime)
    (hmiss : ∀ i, ¬ q i ∣ P i) :
    (∃ k : ℕ, 0 < k ∧ ∀ i, (1 + k * P i).minFac = q i) ↔
      (∀ i j, q i ≤ q j → (P i % q i = P j % q i ↔ q i = q j)) := by
  constructor
  · rintro ⟨k, _, hout⟩ i j hle
    have hdvd (i : ι) : q i ∣ 1 + k * P i := hout i ▸ Nat.minFac_dvd _
    rw [same_residue_iff_dvd (hq i) (hdvd i)]
    constructor
    · intro hd
      have hm := Nat.minFac_le_of_dvd (hq i).two_le hd
      rw [hout j] at hm
      exact le_antisymm hle hm
    · rintro he
      simpa [he] using hdvd j
  · intro hco
    obtain ⟨k, hk, _, hout⟩ := exists_constantStep_bounded P q hP hq hmiss hco
    exact ⟨k, hk, hout⟩


/-- A single input, the product of every prime up to B, distinguishes all constant
steps in the interval [1, B]. Its returned prime is larger than B and fixes the
step modulo that prime. -/
theorem calibrated_step_injective {B k l : ℕ} (hk : 0 < k) (hkB : k ≤ B) (hlB : l ≤ B)
    (heq : (1 + k * primorial B).minFac = (1 + l * primorial B).minFac) : k = l := by
  let P := primorial B
  let p := (1 + k * P).minFac
  have hn : 0 < k * P := Nat.mul_pos hk (primorial_pos B)
  have hp : p.Prime := Nat.minFac_prime (show 1 + k * P ≠ 1 by omega)
  letI : Fact p.Prime := ⟨hp⟩
  have hd : p ∣ 1 + k * P := Nat.minFac_dvd _
  have hroot := (dvd_progression_iff p k P).mp hd
  have hP : (P : ZMod p) ≠ 0 := by
    intro hz
    simp [hz] at hroot
  have hpB : B < p := by
    by_contra! hle
    have hmem : p ∈ (Finset.range (B + 1)).filter Nat.Prime :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩
    exact hP ((ZMod.natCast_eq_zero_iff P p).mpr (Finset.dvd_prod_of_mem id hmem))
  have heq' : p = (1 + l * P).minFac := heq
  have hd' : p ∣ 1 + l * P := heq' ▸ Nat.minFac_dvd _
  have hroot' := (dvd_progression_iff p l P).mp hd'
  have hkl : (k : ZMod p) = (l : ZMod p) :=
    mul_right_cancel₀ hP (add_left_cancel (hroot.trans hroot'.symm))
  simpa [Nat.mod_eq_of_lt (hkB.trans_lt hpB), Nat.mod_eq_of_lt (hlB.trans_lt hpB)]
    using (ZMod.natCast_eq_natCast_iff' k l p).mp hkl


/-- On a finite panel, adding any multiple of the primorial of the largest
observed answer to the step preserves all the observations. -/
theorem constantStep_panel_period {ι : Type*} [Fintype ι]
    (P : ι → ℕ) (hP : ∀ i, 0 < P i) {k : ℕ} (hk : 0 < k) (t : ℕ) (i : ι) :
    (1 + (k + t * panelPrimorial (fun j => (1 + k * P j).minFac)) * P i).minFac =
      (1 + k * P i).minFac := by
  let q := fun j => (1 + k * P j).minFac
  let k' := k + t * panelPrimorial q
  change (1 + k' * P i).minFac = q i
  have hk' : 0 < k' := by dsimp [k']; omega
  have div_iff (p : ℕ) (hp : p.Prime) (hle : p ≤ q i) :
      p ∣ 1 + k' * P i ↔ p ∣ 1 + k * P i := by
    have hi : q i ≤ Finset.univ.sup q := Finset.le_sup (Finset.mem_univ i)
    have hmem : p ∈ (Finset.range (Finset.univ.sup q + 1)).filter Nat.Prime :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩
    have hz : (panelPrimorial q : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (Finset.dvd_prod_of_mem id hmem)
    simp [dvd_progression_iff, k', hz]
  have hki := Nat.mul_pos hk (hP i)
  have hki' := Nat.mul_pos hk' (hP i)
  have hq : (q i).Prime := Nat.minFac_prime (show 1 + k * P i ≠ 1 by omega)
  have hle := Nat.minFac_le_of_dvd hq.two_le
    ((div_iff _ hq le_rfl).mpr (Nat.minFac_dvd _))
  have hr := Nat.minFac_prime (show 1 + k' * P i ≠ 1 by omega)
  exact le_antisymm hle (Nat.minFac_le_of_dvd hr.two_le
    ((div_iff _ hr hle).mp (Nat.minFac_dvd _)))

end ProofDistances
