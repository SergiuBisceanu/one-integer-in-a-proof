import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Exact four-point certificate for the kernel data.

`Edge` enumerates the unordered pairs of distinct proofs E, E⁺, G, F.
`HasSquare` is the graph-theoretic condition for their clique complex to
be a circle: the four included edges form a cycle and both diagonals are
absent. There are exactly three possible choices of a pair of diagonals.
-/

namespace ProofQuartet

noncomputable section

inductive Edge where
  | ePlus | eGoldbach | eFurstenberg | plusGoldbach | plusFurstenberg | goldbachFurstenberg

open Edge

/-- (Dependency Jaccard, relative size difference), in the order of the note's table. -/
def grade : Edge → ℝ × ℝ
  | ePlus               => (1 / 4, 43 / 121)
  | eGoldbach           => (4 / 7, 4 / 43)
  | eFurstenberg        => (2 / 3, 8 / 47)
  | plusGoldbach        => (14 / 23, 35 / 121)
  | plusFurstenberg     => (20 / 29, 27 / 121)
  | goldbachFurstenberg => (22 / 31, 4 / 47)

inductive ProofLabel where
  | euclid | expanded | goldbach | furstenberg

private def endpoints : Edge → ProofLabel × ProofLabel
  | ePlus               => (.euclid, .expanded)
  | eGoldbach           => (.euclid, .goldbach)
  | eFurstenberg        => (.euclid, .furstenberg)
  | plusGoldbach        => (.expanded, .goldbach)
  | plusFurstenberg     => (.expanded, .furstenberg)
  | goldbachFurstenberg => (.goldbach, .furstenberg)

/-- (Closure size, normal-form tree size), from Nikolaou's Table 1. -/
private def counts : ProofLabel → ℕ × ℕ
  | .euclid      => (13, 78)
  | .expanded    => (15, 121)
  | .goldbach    => (17, 86)
  | .furstenberg => (23, 94)

/-- Jaccard distances printed to two decimal places, in hundredths. -/
private def printed : Edge → ℕ
  | ePlus => 25 | eGoldbach => 57 | eFurstenberg => 67
  | plusGoldbach => 61 | plusFurstenberg => 69 | goldbachFurstenberg => 71

/-- Every feasible intersection within half a hundredth of the printed distance.
For union size u and intersection size i, the exact distance is (u-i)/u. -/
def compatibleIntersections (e : Edge) : List ℕ :=
  let a := (counts (endpoints e).1).1
  let b := (counts (endpoints e).2).1
  (List.range (min a b + 1)).filter fun i =>
    let u := a + b - i
    let exactScaled := 200 * (u - i)
    let printedScaled := 2 * printed e * u
    decide (exactScaled ≤ printedScaled + u ∧ printedScaled ≤ exactScaled + u)

def recoveredCommon : Edge → ℕ
  | ePlus => 12
  | _ => 9

theorem unique_intersection (e : Edge) :
    compatibleIntersections e = [recoveredCommon e] := by
  cases e <;> decide

/-- Using the actual definitions of J and S on the source counts. -/
def gradeFromCounts (e : Edge) (i : ℕ) : ℝ × ℝ :=
  let a := counts (endpoints e).1
  let b := counts (endpoints e).2
  (1 - (i : ℝ) / (a.1 + b.1 - i), 1 - (min a.2 b.2 : ℕ) / (max a.2 b.2 : ℕ))

theorem grade_from_rounding (e : Edge) (i : ℕ) (hi : i ∈ compatibleIntersections e) :
    grade e = gradeFromCounts e i := by
  rw [unique_intersection, List.mem_singleton] at hi
  subst i
  cases e <;> norm_num [grade, gradeFromCounts, counts, endpoints, recoveredCommon]

def HasSquare (join : Edge → Prop) : Prop :=
  (join eGoldbach ∧ join eFurstenberg ∧ join plusGoldbach ∧ join plusFurstenberg ∧
    ¬ join ePlus ∧ ¬ join goldbachFurstenberg) ∨
  (join ePlus ∧ join eFurstenberg ∧ join plusGoldbach ∧ join goldbachFurstenberg ∧
    ¬ join eGoldbach ∧ ¬ join plusFurstenberg) ∨
  (join ePlus ∧ join eGoldbach ∧ join plusFurstenberg ∧ join goldbachFurstenberg ∧
    ¬ join eFurstenberg ∧ ¬ join plusGoldbach)

def atCutoffs (r s : ℝ) (e : Edge) : Prop := (grade e).1 ≤ r ∧ (grade e).2 ≤ s

private theorem lowerGrade {e f : Edge} {r s : ℝ}
    (hJ : (grade e).1 ≤ (grade f).1) (hS : (grade e).2 ≤ (grade f).2)
    (hf : atCutoffs r s f) : atCutoffs r s e :=
  ⟨hJ.trans hf.1, hS.trans hf.2⟩

/-- All real cutoffs, including the four boundaries of the rectangle. -/
theorem square_iff_rectangle (r s : ℝ) :
    HasSquare (atCutoffs r s) ↔
      20 / 29 ≤ r ∧ r < 22 / 31 ∧ 35 / 121 ≤ s ∧ s < 43 / 121 := by
  constructor
  · rintro (⟨_, _, hPG, hPF, hEP, hGF⟩ |
      ⟨_, hEF, _, _, hEG, _⟩ | ⟨_, _, hPF, _, hEF, _⟩)
    · refine ⟨hPF.1, ?_, hPG.2, ?_⟩
      · exact lt_of_not_ge (fun h => hGF ⟨h, le_trans (by norm_num [grade]) hPG.2⟩)
      · exact lt_of_not_ge (fun h => hEP ⟨le_trans (by norm_num [grade]) hPF.1, h⟩)
    · exact (hEG (lowerGrade (by norm_num [grade]) (by norm_num [grade]) hEF)).elim
    · exact (hEF (lowerGrade (by norm_num [grade]) (by norm_num [grade]) hPF)).elim
  · rintro ⟨hr, hr', hs, hs'⟩
    left
    refine ⟨?_, ?_, ?_, ?_, fun h => (not_le_of_gt hs') h.2,
      fun h => (not_le_of_gt hr') h.1⟩
    all_goals
      exact ⟨le_trans (by norm_num [grade]) hr, le_trans (by norm_num [grade]) hs⟩

def weightedScore (a b : ℝ) (e : Edge) : ℝ := a * (grade e).1 + b * (grade e).2

/-- No weights or cutoff can produce any of the three chordless cycles. -/
theorem no_weighted_square (a b t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ¬ HasSquare (fun e => weightedScore a b e ≤ t) := by
  rintro (⟨_, _, hPG, _, hEP, hGF⟩ | ⟨_, hEF, _, _, hEG, _⟩ | ⟨_, _, hPF, _, hEF, _⟩)
  all_goals
    simp only [weightedScore, grade, not_le] at *
    linarith

/-- In the structural rectangle a third cutoff only tests the four sides.
The witness distances on the two diagonals can take arbitrary values. -/
theorem square_with_witness_cutoff (r s t u v : ℝ) (w : Edge → ℝ)
    (region : 20 / 29 ≤ r ∧ r < 22 / 31 ∧ 35 / 121 ≤ s ∧ s < 43 / 121)
    (hEG : w eGoldbach = u) (hPG : w plusGoldbach = u)
    (hEF : w eFurstenberg = v) (hPF : w plusFurstenberg = v) :
    HasSquare (fun e => atCutoffs r s e ∧ w e ≤ t) ↔ max u v ≤ t := by
  have noEP : ¬ atCutoffs r s ePlus := fun h => (not_le_of_gt region.2.2.2) h.2
  obtain base | alt | alt := (square_iff_rectangle r s).mpr region
  · obtain ⟨eg, ef, pg, pf, _, noGF⟩ := base
    constructor
    · rintro (⟨eg', ef', _⟩ | alt | alt)
      · exact max_le (hEG ▸ eg'.2) (hEF ▸ ef'.2)
      · exact (noEP alt.1.1).elim
      · exact (noEP alt.1.1).elim
    · intro bound
      obtain ⟨hu, hv⟩ := max_le_iff.mp bound
      exact Or.inl ⟨⟨eg, hEG ▸ hu⟩, ⟨ef, hEF ▸ hv⟩, ⟨pg, hPG ▸ hu⟩, ⟨pf, hPF ▸ hv⟩,
        fun h => noEP h.1, fun h => noGF h.1⟩
  · exact (noEP alt.1).elim
  · exact (noEP alt.1).elim

end
end ProofQuartet
