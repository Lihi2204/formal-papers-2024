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

public import Papers.arxiv_2405_10546.SMMPlanar

/-!
# Equation Lemmas for `SMMPlanar` Definitions

Provides public non-`@[simp]` unfolding equations for `SMMPlanar` definitions (`smmScale`,
`smmScreenRadius`, `smmInScreen`, `smmPtCoord`, `smmBoxOrigin`, `inBoxOpenInterior`, `onWireBool`,
`smmAdj`, `smmSegStepFn`, `smmSegPoints`, and `smmWirePath`) so `SMMPlanar` stays well below the
module line limit.
-/

public section

namespace Papers.arxiv_2405_10546

section SmmPlanarEq

/-- Unfolding equation for `smmScale`. -/
theorem smmScale_eq : smmScale = 16 := rfl

/-- Unfolding equation for `smmScreenRadius`. -/
theorem smmScreenRadius_eq : smmScreenRadius = 32 := rfl

/-- Unfolding equation for `smmInScreen`. -/
theorem smmInScreen_eq (px py x y : ℕ) :
    smmInScreen px py x y =
      decide (px ≤ x + smmScreenRadius ∧ x ≤ px + smmScreenRadius ∧
        py ≤ y + smmScreenRadius ∧ y ≤ py + smmScreenRadius) := rfl

/-- Unfolding equation for `smmPtCoord`. -/
theorem smmPtCoord_eq (p : ℕ × ℕ) :
    smmPtCoord p = (smmScale * p.1 + 8, smmScale * p.2 + 8) := rfl

/-- Unfolding equation for `smmBoxOrigin`. -/
theorem smmBoxOrigin_eq (b : PlanarBox) :
    smmBoxOrigin b = (smmScale * b.x + 8, smmScale * b.y + 8) := rfl

/-- Unfolding equation for `inBoxOpenInterior`. -/
theorem inBoxOpenInterior_eq (b : PlanarBox) (pt : ℕ × ℕ) :
    inBoxOpenInterior b pt =
      decide (smmScale * b.x + 8 < pt.1 ∧ pt.1 < smmScale * (b.x + 5) + 8 ∧
        smmScale * b.y + 8 < pt.2 ∧ pt.2 < smmScale * (b.y + 5) + 8) := rfl

/-- Unfolding equation for `onWireBool`. -/
theorem onWireBool_eq (w : List (ℕ × ℕ)) (pt : ℕ × ℕ) :
    onWireBool w pt =
      (List.range (w.length - 1)).any fun i =>
        match w[i]?, w[i + 1]? with
        | some a, some b => onSegBool a b pt
        | _, _ => false := rfl

/-- Unfolding equation for `smmAdj`. -/
theorem smmAdj_eq (a b : ℕ × ℕ) :
    smmAdj a b =
      decide ((a.1 + 1 = b.1 ∧ a.2 = b.2) ∨ (b.1 + 1 = a.1 ∧ a.2 = b.2) ∨
        (a.1 = b.1 ∧ a.2 + 1 = b.2) ∨ (a.1 = b.1 ∧ b.2 + 1 = a.2)) := rfl

/-- Unfolding equation for `smmSegStepFn`. -/
theorem smmSegStepFn_eq (a b : ℕ × ℕ) (d : ℕ) :
    smmSegStepFn a b d =
      let k := d + 1
      if a.1 + 1 = b.1 then (smmScale * a.1 + 8 + k, smmScale * a.2 + 8)
      else if b.1 + 1 = a.1 then (smmScale * a.1 + 8 - k, smmScale * a.2 + 8)
      else if a.2 + 1 = b.2 then (smmScale * a.1 + 8, smmScale * a.2 + 8 + k)
      else (smmScale * a.1 + 8, smmScale * a.2 + 8 - k) := rfl

/-- Unfolding equation for `smmSegPoints`. -/
theorem smmSegPoints_eq (a b : ℕ × ℕ) :
    smmSegPoints a b = (List.range smmScale).map (smmSegStepFn a b) := rfl

/-- Equation lemma for `smmWirePath` on the empty list. -/
theorem smmWirePath_nil : smmWirePath [] = [] := rfl

/-- Equation lemma for `smmWirePath` on a singleton list. -/
theorem smmWirePath_singleton (a : ℕ × ℕ) : smmWirePath [a] = [] := rfl

/-- Equation lemma for `smmWirePath` on a list of length at least two. -/
theorem smmWirePath_cons_cons (a b : ℕ × ℕ) (rest : List (ℕ × ℕ)) :
    smmWirePath (a :: b :: rest) = smmSegPoints a b ++ smmWirePath (b :: rest) := rfl

/-- General unfolding equation for `smmWirePath`. -/
theorem smmWirePath_eq (w : List (ℕ × ℕ)) :
    smmWirePath w =
      match w with
      | [] => []
      | [_] => []
      | a :: b :: rest => smmSegPoints a b ++ smmWirePath (b :: rest) := by
  rcases w with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> rfl

end SmmPlanarEq

end Papers.arxiv_2405_10546
