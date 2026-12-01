import ConstantStep
import WitnessSelector
import PanelGeometry
import LoopCertificate
import ProofQuartet
import WitnessPanel

/-! Entry point and small worked examples in the note. -/

namespace ProofDistances

/-- Two inputs (empty set, singleton {2}) exhibit a square with four constant steps. -/
theorem example_square :
    [38, 104, 324, 24].map (fun k : ℕ => ((1 + k).minFac, (1 + k * 2).minFac)) =
      [(3, 7), (3, 11), (5, 11), (5, 7)] := by
  norm_num [List.map_cons, List.map_nil]

/-- One run on {2,3,5} distinguishes all positive steps up to five. -/
theorem example_calibration :
    [1, 2, 3, 4, 5].map (fun k : ℕ => (1 + k * 30).minFac) = [31, 61, 7, 11, 151] := by
  norm_num [List.map_cons, List.map_nil]

end ProofDistances
