import PanelGeometry
import Mathlib.Tactic

/-! Integer edge cocycles on two-input witness profiles. The threshold is one
mismatch in two inputs. The certificate uses the full set of profiles; any
extra vertices and their triangles are included in the cocycle equations. -/

namespace ProofDistances.LoopCertificate

variable {A B : Type*}

/-- Adjacency, including equality, at Hamming distance at most one coordinate. -/
def Adj (x y : A × B) : Prop := x.1 = y.1 ∨ x.2 = y.2

abbrev EdgeForm (A B : Type*) := A × B → A × B → ℤ

/-- Only edge values are used. Allowing repeated vertices in the triangle
equation also imposes zero on a point and antisymmetry on reversed edges. -/
def ClosedOn (X : Set (A × B)) (ω : EdgeForm A B) : Prop :=
  ∀ x y z : X, Adj x.val y.val → Adj y.val z.val → Adj x.val z.val →
    ω x.val y.val + ω y.val z.val = ω x.val z.val

/-- A simplicial coboundary is the oriented difference of a vertex potential. -/
def ExactOn (X : Set (A × B)) (ω : EdgeForm A B) : Prop :=
  ∃ f : X → ℤ, ∀ x y : X, Adj x.val y.val → ω x.val y.val = f y - f x

/-- Sum of the four oriented edge values around a rectangle. -/
def period (ω : EdgeForm A B) (r s : A) (c d : B) : ℤ :=
  ω (r,c) (r,d) + ω (r,d) (s,d) + ω (s,d) (s,c) + ω (s,c) (r,c)

theorem exact_period_zero {X : Set (A × B)} {ω : EdgeForm A B} (h : ExactOn X ω)
    {r s : A} {c d : B} (hrc : (r,c) ∈ X) (hrd : (r,d) ∈ X)
    (hsd : (s,d) ∈ X) (hsc : (s,c) ∈ X) : period ω r s c d = 0 := by
  obtain ⟨f, hf⟩ := h
  have h₁ := hf ⟨_, hrc⟩ ⟨_, hrd⟩ (Or.inl rfl)
  have h₂ := hf ⟨_, hrd⟩ ⟨_, hsd⟩ (Or.inr rfl)
  have h₃ := hf ⟨_, hsd⟩ ⟨_, hsc⟩ (Or.inl rfl)
  have h₄ := hf ⟨_, hsc⟩ ⟨_, hrc⟩ (Or.inr rfl)
  unfold period
  change ω (r,c) (r,d) = _ at h₁
  change ω (r,d) (s,d) = _ at h₂
  change ω (s,d) (s,c) = _ at h₃
  change ω (s,c) (r,c) = _ at h₄
  rw [h₁, h₂, h₃, h₄]
  ring

section
variable [DecidableEq A] [DecidableEq B]

/-- On one row, take the change in the indicator of column d. All other
edges carry zero. -/
def rowForm (r : A) (d : B) (x y : A × B) : ℤ :=
  if x.1 = r ∧ y.1 = r then
    (if y.2 = d then 1 else 0) - (if x.2 = d then 1 else 0)
  else 0

omit [DecidableEq A] [DecidableEq B] in
private theorem triangle_axes (x y z : A × B) (hxy : Adj x y) (hyz : Adj y z)
    (hxz : Adj x z) :
    (x.1 = y.1 ∧ y.1 = z.1) ∨ (x.2 = y.2 ∧ y.2 = z.2) := by
  unfold Adj at *
  grind

theorem rowForm_closed (X : Set (A × B)) (r : A) (d : B) :
    ClosedOn X (rowForm r d) := by
  intro x y z hxy hyz hxz
  rcases triangle_axes _ _ _ hxy hyz hxz with ⟨hr, hs⟩ | ⟨hc, hd⟩
  · by_cases h : z.val.1 = r
    · simp [rowForm, hr, hs, h]
    · simp [rowForm, hr, hs, h]
  · simp [rowForm, hc, hd]

private theorem rowForm_period (r a b : A) (c d : B)
    (hbase : b ≠ r) (hcols : c ≠ d) :
    period (rowForm r d) a b c d = if a = r then 1 else 0 := by
  by_cases h : a = r <;> simp [period, rowForm, hbase, hcols, h]

/-- A rectangle detects a nonexact cocycle even after adding arbitrary
other vertices to the full induced clique complex. -/
theorem rectangle_detects {X : Set (A × B)} {r s : A} {c d : B}
    (hrs : r ≠ s) (hcd : c ≠ d) (hrc : (r,c) ∈ X) (hrd : (r,d) ∈ X)
    (hsd : (s,d) ∈ X) (hsc : (s,c) ∈ X) :
    ClosedOn X (rowForm r d) ∧ ¬ExactOn X (rowForm r d) := by
  refine ⟨rowForm_closed X r d, fun hex => ?_⟩
  have h := exact_period_zero hex hrc hrd hsd hsc
  rw [rowForm_period _ _ _ _ _ hrs.symm hcd] at h
  simp at h

/-- A finite combination of edge forms. -/
def combination {ι : Type*} (ω : ι → EdgeForm A B) (s : Finset ι) (a : ι → ℤ) :
    EdgeForm A B := fun x y => ∑ i ∈ s, a i * ω i x y

omit [DecidableEq A] [DecidableEq B] in
private theorem period_combination {ι : Type*} (ω : ι → EdgeForm A B)
    (s : Finset ι) (a : ι → ℤ) (r r₀ : A) (c d : B) :
    period (combination ω s a) r r₀ c d = ∑ i ∈ s, a i * period (ω i) r r₀ c d := by
  simp only [period, combination, mul_add, Finset.sum_add_distrib]

/-- The cocycles from distinct rows are integrally independent modulo
coboundaries. For each coefficient, use the rectangle on its row and the
base row, keeping the columns fixed. -/
theorem rowForms_independent {ι : Type*} {X : Set (A × B)} (rows : ι → A)
    (hinj : Function.Injective rows) (base : A) (hbase : ∀ i, base ≠ rows i)
    {c d : B} (hcd : c ≠ d) (hbasec : (base,c) ∈ X) (hbased : (base,d) ∈ X)
    (hrc : ∀ i, (rows i,c) ∈ X) (hrd : ∀ i, (rows i,d) ∈ X)
    (s : Finset ι) (a : ι → ℤ) (hex : ExactOn X (combination (fun i => rowForm (rows i) d) s a)) :
    ∀ j ∈ s, a j = 0 := by
  classical
  intro j hj
  have h := exact_period_zero hex (hrc j) (hrd j) hbased hbasec
  rw [period_combination] at h
  simpa [rowForm_period _ _ _ _ _ (hbase _) hcd, hinj.eq_iff, Finset.sum_ite_eq, hj] using h

end

/-- Actual output pairs of one constant-step realizer on two prescribed inputs. -/
def constantProfiles (P : Fin 2 → ℕ) : Set (ℕ × ℕ) :=
  {v | ∃ k : ℕ, 0 < k ∧ (1 + k * P 0).minFac = v.1 ∧ (1 + k * P 1).minFac = v.2}

/-- A countable family of integer simplicial 1-cocycles on the full two-input
constant-step space, independent modulo coboundaries. -/
theorem constantProfiles_independent (P : Fin 2 → ℕ) (hp : ∀ i, 0 < P i)
    (hi : Function.Injective P) :
    ∃ ω : ℕ → EdgeForm ℕ ℕ, (∀ i, ClosedOn (constantProfiles P) (ω i)) ∧
      ∀ (s : Finset ℕ) (a : ℕ → ℤ), ExactOn (constantProfiles P) (combination ω s a) →
        ∀ j ∈ s, a j = 0 := by
  obtain ⟨L, hL, hk⟩ := ProofDistances.independent_constant_palettes P hp hi
  have full (i j : ℕ) : (L 0 i, L 1 j) ∈ constantProfiles P := by
    obtain ⟨k, hpos, hout⟩ := hk ![i, j]
    refine ⟨k, hpos, ?_, ?_⟩
    · simpa using hout 0
    · simpa using hout 1
  let rows (i : ℕ) := L 0 (i + 1)
  have hinj : Function.Injective rows := fun i j h => by
    have := hL 0 h
    omega
  have hbase (i : ℕ) : L 0 0 ≠ rows i := fun h => by
    have := hL 0 h
    omega
  have hcd : L 1 0 ≠ L 1 1 := (hL 1).ne (by decide)
  refine ⟨fun i => rowForm (rows i) (L 1 1), fun i => rowForm_closed _ _ _, ?_⟩
  exact rowForms_independent rows hinj (L 0 0) hbase hcd (full 0 0) (full 0 1)
    (fun i => full (i+1) 0) (fun i => full (i+1) 1)

/-- The cocycle and coboundary spaces use all edge equations, including
degenerate ones. Values assigned to nonedges disappear in the quotient. -/
def cocycles (X : Set (A × B)) : Submodule ℤ (EdgeForm A B) where
  carrier := {u | ClosedOn X u}
  zero_mem' := by intro x y z _ _ _; rfl
  add_mem' {u v} hu hv := by
    intro x y z hxy hyz hxz
    have hu' := hu x y z hxy hyz hxz
    have hv' := hv x y z hxy hyz hxz
    simp only [Pi.add_apply]
    omega
  smul_mem' a u hu := by
    intro x y z hxy hyz hxz
    simp only [Pi.smul_apply, ← smul_add, hu x y z hxy hyz hxz]

def coboundaries (X : Set (A × B)) : Submodule ℤ (EdgeForm A B) where
  carrier := {u | ExactOn X u}
  zero_mem' := ⟨0, by intro x y h; simp⟩
  add_mem' {u v} hu hv := by
    obtain ⟨f, hf⟩ := hu
    obtain ⟨g, hg⟩ := hv
    refine ⟨f + g, fun x y hxy => ?_⟩
    simp only [Pi.add_apply, hf x y hxy, hg x y hxy]
    ring
  smul_mem' a u hu := by
    obtain ⟨f, hf⟩ := hu
    exact ⟨a • f, fun x y hxy => by simp [hf x y hxy, mul_sub]⟩

theorem coboundaries_le_cocycles (X : Set (A × B)) : coboundaries X ≤ cocycles X := by
  rintro ω ⟨f, hf⟩ x y z hxy hyz hxz
  rw [hf x y hxy, hf y z hyz, hf x z hxz]
  ring

/-- Integral simplicial cohomology in degree one of the induced flag complex,
written directly as triangle cocycles modulo vertex coboundaries. -/
abbrev FirstCohomology (X : Set (A × B)) :=
  (cocycles X) ⧸ (coboundaries X).comap (cocycles X).subtype

theorem independent_firstCohomology (P : Fin 2 → ℕ) (hp : ∀ i, 0 < P i)
    (hi : Function.Injective P) :
    ∃ c : ℕ → FirstCohomology (constantProfiles P), LinearIndependent ℤ c := by
  let X := constantProfiles P
  obtain ⟨ω, hclosed, hcoeff⟩ := constantProfiles_independent P hp hi
  let lift (i : ℕ) : cocycles X := ⟨ω i, hclosed i⟩
  let boundaries := (coboundaries X).comap (cocycles X).subtype
  refine ⟨fun i => boundaries.mkQ (lift i), linearIndependent_iff'.mpr ?_⟩
  intro s a heq
  have hzero : boundaries.mkQ (∑ i ∈ s, a i • lift i) = 0 := by
    simpa only [map_sum, map_smul] using heq
  have hmem := (Submodule.Quotient.mk_eq_zero boundaries).mp hzero
  apply hcoeff s a
  change ExactOn X _
  change (↑(∑ i ∈ s, a i • lift i : cocycles X) : EdgeForm ℕ ℕ) ∈ coboundaries X at hmem
  have hform : (↑(∑ i ∈ s, a i • lift i : cocycles X) : EdgeForm ℕ ℕ) = combination ω s a := by
    ext x y
    simp [Finset.sum_apply, combination, lift]
  rw [hform] at hmem
  exact hmem

end ProofDistances.LoopCertificate
