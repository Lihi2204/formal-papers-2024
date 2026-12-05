module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: MIT Hardness Group, Erik D. Demaine, Lilly
   Hall, Hayashi Layers, Ricardo Ruiz, Naveen Venkat, "You Can't Solve These Super Mario Bros.
   Levels: Undecidable Mario Games", arXiv:2405.10546, https://arxiv.org/abs/2405.10546, DOI:
   https://doi.org/10.1016/j.tcs.2025.115549. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_10546.PlanarCompleteness

/-!
# Equation Lemmas for `PlanarCompleteness` Definitions

Provides public non-`@[simp]` unfolding equations for `wireEndsOf`, `xoverOuterPorts`,
`xoverExpectedEnds`, `gadExpectedEnds`, and `wireCellExpectedEnds`, kept in a companion module so
`PlanarCompleteness` stays under the line limit.
-/

public section

namespace Papers.arxiv_2405_10546

section PlanarCompletenessEq

/-- Unfolding equation for `wireEndsOf`. -/
theorem wireEndsOf_eq (w : List (ℕ × ℕ)) :
    wireEndsOf w =
      match w.head?, w[w.length - 1]? with
      | some a, some b => some (a, b)
      | _, _ => none := rfl

/-- Unfolding equation for `xoverOuterPorts`. -/
theorem xoverOuterPorts_eq (o : XoverOrient) :
    xoverOuterPorts o =
      match o with
      | .we_ns => ((0, 20), (20, 39), (39, 20), (20, 0))
      | .ns_ew => ((20, 39), (39, 20), (20, 0), (0, 20))
      | .ew_sn => ((39, 20), (20, 0), (0, 20), (20, 39))
      | .sn_we => ((20, 0), (0, 20), (20, 39), (39, 20)) := by
  cases o <;> rfl

/-- Unfolding equation for `xoverExpectedEnds`. -/
theorem xoverExpectedEnds_eq (o : XoverOrient) :
    xoverExpectedEnds o =
      let (in1, in2, out1, out2) := xoverOuterPorts o
      [ some ((17, 17), (19, 20)), some ((19, 22), (19, 20)),
        some ((19, 20), (22, 17)), some ((19, 20), (19, 18)),
        some (in1, (17, 15)), some (in2, (19, 27)),
        some ((22, 15), out1), some ((19, 13), out2) ] := rfl

/-- Unfolding equation for `gadExpectedEnds`. -/
theorem gadExpectedEnds_eq :
    gadExpectedEnds =
      [ some ((20, 39), (100, 17)), some ((100, 19), (60, 39)),
        some ((100, 39), (102, 20)), some ((140, 39), (105, 19)),
        some ((105, 17), (180, 39)), some ((102, 15), (220, 39)) ] := rfl

/-- Unfolding equation for `wireCellExpectedEnds`. -/
theorem wireCellExpectedEnds_eq (wk : WireCellKind) :
    wireCellExpectedEnds wk =
      match wk with
      | .horizWE => [some ((0, 20), (39, 20))]
      | .horizEW => [some ((39, 20), (0, 20))]
      | .topCapLeft => [some ((20, 0), (39, 20))]
      | .botCapLeft => [some ((39, 20), (20, 39))]
      | .topCapRight => [some ((0, 20), (20, 0))]
      | .botCapRight => [some ((20, 39), (0, 20))]
      | .tapTop =>
          [some ((0, 20), (20, 20)), some ((20, 20), (39, 20)), some ((20, 20), (20, 39))]
      | .tapBot =>
          [some ((0, 20), (20, 20)), some ((20, 20), (39, 20)), some ((20, 20), (20, 0))] := by
  cases wk <;> rfl

end PlanarCompletenessEq

end Papers.arxiv_2405_10546
