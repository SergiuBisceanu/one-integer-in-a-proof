import ConstantStep
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.PrimeFin

/-! Products of disjoint prime alphabets in the profiles of constant steps.
The distance used in the paper divides the mismatch count below by the panel size. -/

namespace ProofDistances

/-- Count the inputs on which two finite-panel outputs differ. -/
def mismatches {ι α : Type*} [Fintype ι] [DecidableEq α] (u v : ι → α) : ℕ :=
  (Finset.univ.filter fun i => u i ≠ v i).card

private noncomputable def label (bound row symbol : ℕ) : ℕ :=
  Nat.nth Nat.Prime (bound + 1 + Nat.pair row symbol)

private theorem label_prime (b i c : ℕ) : (label b i c).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOf_prime _

private theorem lt_label (b i c : ℕ) : b < label b i c := by
  apply lt_of_lt_of_le _ ((Nat.nth_strictMono Nat.infinite_setOf_prime).id_le _)
  change b < b + 1 + Nat.pair i c
  omega

private theorem label_eq {b i j c d : ℕ} :
    label b i c = label b j d ↔ i = j ∧ c = d := by
  constructor
  · intro h
    have := (Nat.nth_strictMono Nat.infinite_setOf_prime).injective h
    have hpair : Nat.pair i c = Nat.pair j d := by omega
    simpa using congrArg Nat.unpair hpair
  · rintro ⟨rfl, rfl⟩
    rfl

/-- On every finite nonempty panel of distinct positive inputs, the outputs of
positive constant steps contain an isometric copy of all natural-valued words. -/
theorem independent_constant_profiles {n : ℕ} [NeZero n]
    (P : Fin n → ℕ) (positive : ∀ i, 0 < P i) (distinct : Function.Injective P) :
    ∃ L : Fin n → ℕ → ℕ,
      (∀ i c, (L i c).Prime ∧ ∀ j, P j < L i c) ∧
      (∀ i, Function.Injective (L i)) ∧
      (∀ u : Fin n → ℕ, ∃ k : ℕ, 0 < k ∧ ∀ i, (1 + k * P i).minFac = L i (u i)) ∧
      ∀ u v : Fin n → ℕ,
        mismatches (fun i => L i (u i)) (fun i => L i (v i)) = mismatches u v := by
  let B := Finset.univ.sup P
  let L (i : Fin n) (c : ℕ) := label B i.val c
  have large (j i : Fin n) (c : ℕ) : P j < L i c :=
    lt_of_le_of_lt (Finset.le_sup (Finset.mem_univ j)) (lt_label B i c)
  refine ⟨L, fun i c => ⟨label_prime B i c, fun j => large j i c⟩,
    fun _ _ _ h => (label_eq.mp h).2, ?_, ?_⟩
  · intro u
    apply (exists_constantStep_iff P (fun i => L i (u i)) positive
      (fun i => label_prime B i (u i))
      (fun i => Nat.not_dvd_of_pos_of_lt (positive i) (large i i (u i)))).mpr
    intro i j _
    rw [Nat.mod_eq_of_lt (large i i (u i)), Nat.mod_eq_of_lt (large j i (u i))]
    constructor
    · intro h
      rw [distinct h]
    · intro h
      exact congrArg P (Fin.ext (label_eq.mp h).1)
  · intro u v
    unfold mismatches
    congr 1
    ext i
    simp [L, label_eq]

/-- The coordinatewise form used to find rectangles in the two-input space. -/
theorem independent_constant_palettes {n : ℕ} [NeZero n]
    (P : Fin n → ℕ) (positive : ∀ i, 0 < P i) (distinct : Function.Injective P) :
    ∃ L : Fin n → ℕ → ℕ, (∀ i, Function.Injective (L i)) ∧
      ∀ u : Fin n → ℕ, ∃ k : ℕ, 0 < k ∧ ∀ i, (1 + k * P i).minFac = L i (u i) := by
  obtain ⟨L, _, hinj, hfit, _⟩ := independent_constant_profiles P positive distinct
  exact ⟨L, hinj, hfit⟩

end ProofDistances
