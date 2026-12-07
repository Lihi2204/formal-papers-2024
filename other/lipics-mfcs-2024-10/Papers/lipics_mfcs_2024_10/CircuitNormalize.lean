module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melissa Antonelli, Arnaud Durand, and
   Juha Kontinen, "A New Characterization of $\\mathrm{FAC}^{0}$ via Discrete Ordinary
   Differential Equations", lipics-mfcs-2024-10, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2024.10. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import «Papers».lipics_mfcs_2024_10.DirectCompletenessNormal

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strict Normal-Form Circuit Normalizers (`normalizeACFam`, `normalizeTCFam`)

Normalizes arbitrary `AC⁰` and `TC⁰` layered circuit families into the strict Section 3.4
alternating normal forms (`IsStrictACNormalForm`, `IsStrictTCNormalForm`) while preserving the
computed function, establishing Propositions 28 and 31 over `{C, L₀ⁱⁿ, L₀¬}` for all non-uniform
`FAC⁰` / `FTC⁰` functions.
-/

public section

namespace Papers.lipics_mfcs_2024_10

open Finset
/-! ### Normalizers Into Strict Alternating Normal Form -/

private theorem two_mul_width_le_succ_deg (n deg : ℕ) :
    2 * (n + 2) ^ deg ≤ (n + 2) ^ (deg + 1) := by
  rw [pow_succ']
  exact Nat.mul_le_mul_right _ (by omega)

/-- Layer-0 gate normalization avoiding `.const true` unconditionally and avoiding `.const _`
whenever `0 < p * n`. -/
@[expose] def normGate0 {p : ℕ} (F : LayeredCircuitFam p) (n : ℕ)
    (a : Fin ((n + 2) ^ (F.deg + 1))) : LayeredGateKind :=
  let W := (F.circ n).width
  if 0 < p * n then
    if ha : a.1 < W then
      match (F.circ n).gate0 ⟨a.1, ha⟩ with
      | .input pos => .input pos
      | .not pos => .not pos
      | _ => .input 0
    else .input 0
  else .const false

theorem normGate0_spec {p : ℕ} (F : LayeredCircuitFam p) (n : ℕ)
    (a : Fin ((n + 2) ^ (F.deg + 1))) :
    ((∃ pos < p * n, normGate0 F n a = .input pos ∨ normGate0 F n a = .not pos) ∨
      (∃ val : Bool, normGate0 F n a = .const val)) ∧
    normGate0 F n a ≠ .const true ∧
    (0 < p * n → ∀ val, normGate0 F n a ≠ .const val) := by
  dsimp only [normGate0]
  by_cases hpn : 0 < p * n
  · simp only [hpn, ↓reduceIte]
    by_cases ha : a.1 < (F.circ n).width
    · simp only [ha, ↓reduceDIte]
      rcases (F.circ n).hgate0 ⟨a.1, ha⟩ with ⟨pos, hpos, hgk | hgk⟩ | ⟨val, hgk⟩ <;>
        simp only [hgk]
      · exact ⟨Or.inl ⟨pos, hpos, Or.inl rfl⟩,
          fun h ↦ LayeredGateKind.noConfusion h, fun _ _ h ↦ LayeredGateKind.noConfusion h⟩
      · exact ⟨Or.inl ⟨pos, hpos, Or.inr rfl⟩,
          fun h ↦ LayeredGateKind.noConfusion h, fun _ _ h ↦ LayeredGateKind.noConfusion h⟩
      · exact ⟨Or.inl ⟨0, hpn, Or.inl rfl⟩,
          fun h ↦ LayeredGateKind.noConfusion h, fun _ _ h ↦ LayeredGateKind.noConfusion h⟩
    · simp only [ha, ↓reduceDIte]
      exact ⟨Or.inl ⟨0, hpn, Or.inl rfl⟩,
        fun h ↦ LayeredGateKind.noConfusion h, fun _ _ h ↦ LayeredGateKind.noConfusion h⟩
  · simp only [hpn, ↓reduceIte]
    exact ⟨Or.inr ⟨false, rfl⟩,
      fun h ↦ by injection h with h'; exact Bool.noConfusion h', fun h _ _ ↦ False.elim h⟩

private theorem decide_exists_eq {m : ℕ} (u : ℕ) (P : Fin m → Bool) (hu : u < m) :
    decide (∃ a : Fin m, decide (a.1 = u) = true ∧ P a = true) = P ⟨u, hu⟩ := by
  cases hp : P ⟨u, hu⟩
  · simp only [decide_eq_false_iff_not, not_exists, not_and, decide_eq_true_eq]
    intro a ha; have : a = ⟨u, hu⟩ := Fin.ext ha; rw [this, hp]; simp
  · simp only [decide_eq_true_eq]; exact ⟨⟨u, hu⟩, rfl, hp⟩

private theorem decide_forall_eq {m : ℕ} (u : ℕ) (P : Fin m → Bool) (hu : u < m) :
    decide (∀ a : Fin m, decide (a.1 = u) = true → P a = true) = P ⟨u, hu⟩ := by
  cases hp : P ⟨u, hu⟩
  · simp only [decide_eq_false_iff_not, not_forall, decide_eq_true_eq, exists_prop]
    exact ⟨⟨u, hu⟩, rfl, by simp [hp]⟩
  · simp only [decide_eq_true_eq]
    intro a ha; have : a = ⟨u, hu⟩ := Fin.ext ha; rw [this, hp]

/-- Edge predicate for `normalizeACFam`:
- `e = 0, 1`: simulate `(F.circ n).gate0` on `0 .. W - 1`, `false` on `W .. W' - 1`.
- `e = 2*k + 2, 2*k + 3`: simulate `(F.circ n).gateLayer k`, preserving `C.evalLayer x k` on
  shadow wires `W .. 2*W - 1` at `e = 2*k + 2`.
- `e = 2*F.depth + 2, 2*F.depth + 3`: mask outputs `w < (F.circ n).outWidth`. -/
@[expose] def normACEdge {p : ℕ} (F : LayeredCircuitFam p) (n : ℕ)
    (e : Fin (2 * F.depth + 4)) (u w : Fin ((n + 2) ^ (F.deg + 1))) : Bool :=
  let W := (F.circ n).width
  if _he0 : e.1 = 0 then
    if hw : w.1 < W then
      if (F.circ n).gate0 ⟨w.1, hw⟩ = .const false then false else decide (u.1 = w.1)
    else false
  else if _he1 : e.1 = 1 then
    if hw : w.1 < W then
      if (F.circ n).gate0 ⟨w.1, hw⟩ = .const true then false else decide (u.1 = w.1)
    else decide (u.1 = w.1)
  else if he : e.1 < 2 * F.depth + 2 then
    let k : ℕ := (e.1 - 2) / 2
    have hk : k < (F.circ n).depth := by rw [F.hdepth n]; omega
    if e.1 % 2 = 0 then
      if hw : w.1 < W then
        if (F.circ n).gateLayer ⟨k, hk⟩ ⟨w.1, hw⟩ = .or then
          if hu : u.1 < W then (F.circ n).edge ⟨k, hk⟩ ⟨u.1, hu⟩ ⟨w.1, hw⟩ else false
        else false
      else decide (W ≤ w.1 ∧ w.1 < 2 * W ∧ u.1 = w.1 - W)
    else
      if hw : w.1 < W then
        if (F.circ n).gateLayer ⟨k, hk⟩ ⟨w.1, hw⟩ = .or then decide (u.1 = w.1)
        else decide (W ≤ u.1 ∧ u.1 < 2 * W) &&
          if hu' : u.1 - W < W then (F.circ n).edge ⟨k, hk⟩ ⟨u.1 - W, hu'⟩ ⟨w.1, hw⟩ else false
      else false
  else if e.1 = 2 * F.depth + 2 then
    decide (w.1 < (F.circ n).outWidth ∧ u.1 = w.1)
  else decide (u.1 = w.1)

/-- Normalize any `LayeredCircuitFam p` into strict Section 3.4.1 alternating normal form. -/
@[expose] def normalizeACFam {p : ℕ} (F : LayeredCircuitFam p) : LayeredCircuitFam p where
  depth := 2 * F.depth + 4
  deg := F.deg + 1
  circ n :=
    { depth := 2 * F.depth + 4
      width := (n + 2) ^ (F.deg + 1)
      outWidth := (n + 2) ^ (F.deg + 1)
      hout_le := le_rfl
      gate0 := normGate0 F n
      hgate0 a := (normGate0_spec F n a).1
      gateLayer e _ := if e.1 % 2 = 0 then .or else .and
      hgateLayer e _ := by split_ifs <;> simp
      edge := normACEdge F n }
  hdepth _ := rfl
  hwidth _ := rfl

theorem normalizeACFam_isStrictNormal {p : ℕ} (F : LayeredCircuitFam p) :
    (normalizeACFam F).IsStrictACNormalForm := by
  refine ⟨fun n ↦ ⟨by dsimp [normalizeACFam]; omega, fun e a ↦ ?_⟩, ?_, fun _ ↦ rfl⟩
  · dsimp only [normalizeACFam]; split_ifs <;> rfl
  · intro n a; exact (normGate0_spec F n a).2.1

theorem normalizeACFam_noConstFalse_pos {p : ℕ} (F : LayeredCircuitFam p)
    {n : ℕ} (hpn : 0 < p * n) (a : Fin ((normalizeACFam F).circ n).width) (val : Bool) :
    ((normalizeACFam F).circ n).gate0 a ≠ .const val :=
  (normGate0_spec F n a).2.2 hpn val

theorem normalizeACFam_computes {p : ℕ} {F : LayeredCircuitFam p} (hAC : F.IsPureAC)
    {f : (Fin p → ℕ) → ℕ} (hcomp : F.Computes f) : (normalizeACFam F).Computes f := by
  intro n v hv
  set C := F.circ n
  set CN := (normalizeACFam F).circ n
  let x := encodeArgs n v
  have h2W : 2 * C.width ≤ CN.width := by
    dsimp only [C, CN, normalizeACFam]; rw [F.hwidth n]; exact two_mul_width_le_succ_deg n F.deg
  have hCNw : CN.width = (n + 2) ^ (F.deg + 1) := rfl
  have hCNd : CN.depth = 2 * F.depth + 4 := rfl
  have hlayer2 : ∀ w : Fin C.width,
      CN.evalLayer x 2 ⟨w.1, lt_of_lt_of_le (by omega) h2W⟩ = C.evalLayer x 0 w := by
    intro w
    have hwCN : w.1 < CN.width := lt_of_lt_of_le (by omega) h2W
    have hwN : w.1 < (n + 2) ^ (F.deg + 1) := hCNw ▸ hwCN
    have h0D : 0 < CN.depth := by rw [hCNd]; omega
    have h1D : 1 < CN.depth := by rw [hCNd]; omega
    have hl1 : CN.evalLayer x 1 ⟨w.1, hwCN⟩ =
        if C.gate0 w = .const false then false else CN.evalLayer x 0 ⟨w.1, hwCN⟩ := by
      conv_lhs => rw [LayeredCircuit.evalLayer]
      have hgl1 : CN.gateLayer ⟨0, h0D⟩ ⟨w.1, hwCN⟩ = .or := rfl
      simp only [h0D, ↓reduceDIte, hgl1]
      change decide (∃ a : Fin CN.width,
        normACEdge F n ⟨0, hCNd ▸ h0D⟩ a ⟨w.1, hwN⟩ = true ∧ CN.evalLayer x 0 a = true) = _
      have hedge : ∀ a : Fin CN.width,
          normACEdge F n ⟨0, hCNd ▸ h0D⟩ a ⟨w.1, hwN⟩ =
            if C.gate0 w = .const false then false else decide (a.1 = w.1) := fun a ↦ by
        dsimp only [normACEdge, C]; simp
      simp only [hedge]
      by_cases hcf : C.gate0 w = .const false
      · simp [hcf]
      · simp only [hcf, ↓reduceIte]
        exact decide_exists_eq w.1 (CN.evalLayer x 0) hwCN
    conv_lhs => rw [LayeredCircuit.evalLayer]
    have hgl2 : CN.gateLayer ⟨1, h1D⟩ ⟨w.1, hwCN⟩ = .and := by
      change (if 1 % 2 = 0 then LayeredGateKind.or else .and) = .and; simp
    simp only [h1D, ↓reduceDIte, hgl2]
    change decide (∀ a : Fin CN.width,
      normACEdge F n ⟨1, hCNd ▸ h1D⟩ a ⟨w.1, hwN⟩ = true → CN.evalLayer x 1 a = true) = _
    have hedge : ∀ a : Fin CN.width,
        normACEdge F n ⟨1, hCNd ▸ h1D⟩ a ⟨w.1, hwN⟩ =
          if C.gate0 w = .const true then false else decide (a.1 = w.1) := fun a ↦ by
      dsimp only [normACEdge, C]; simp
    simp only [hedge]
    by_cases hct : C.gate0 w = .const true
    · simp [hct, LayeredCircuit.evalLayer, C]
    · simp only [hct, ↓reduceIte]
      have hl1eq : CN.evalLayer x 1 ⟨w.1, hwCN⟩ = C.evalLayer x 0 w := by
        rw [hl1]
        by_cases hcf : C.gate0 w = .const false
        · simp [hcf, LayeredCircuit.evalLayer, C]
        · simp only [hcf, ↓reduceIte]
          dsimp only [LayeredCircuit.evalLayer, CN, normalizeACFam, normGate0]
          rcases C.hgate0 w with ⟨pos, hpos, hgk | hgk⟩ | ⟨val, hgk⟩
          · have hpn : 0 < p * n := Nat.lt_of_le_of_lt (Nat.zero_le pos) hpos
            simp [hpn, w.2, hgk, hpos, C]
          · have hpn : 0 < p * n := Nat.lt_of_le_of_lt (Nat.zero_le pos) hpos
            simp [hpn, w.2, hgk, hpos, C]
          · cases val
            · exact absurd hgk hcf
            · exact absurd hgk hct
      rw [← hl1eq]
      exact decide_forall_eq w.1 (CN.evalLayer x 1) hwCN
  have hind : ∀ k ≤ F.depth, ∀ w : Fin C.width,
      CN.evalLayer x (2 * k + 2) ⟨w.1, lt_of_lt_of_le (by omega) h2W⟩ = C.evalLayer x k w := by
    intro k
    induction k with
    | zero => exact fun _ w ↦ hlayer2 w
    | succ k ih =>
      intro hk w
      have hwCN : w.1 < CN.width := lt_of_lt_of_le (by omega) h2W
      have hwN : w.1 < (n + 2) ^ (F.deg + 1) := hCNw ▸ hwCN
      have hk_le : k ≤ F.depth := by omega
      have ih' := ih hk_le
      have hkC : k < C.depth := (F.hdepth n).symm ▸ hk
      have he1_lt : 2 * k + 2 < CN.depth := by rw [hCNd]; omega
      have he2_lt : 2 * k + 3 < CN.depth := by rw [hCNd]; omega
      have hev1 : (2 * k + 2) % 2 = 0 := by omega
      have hodd2 : (2 * k + 3) % 2 ≠ 0 := by omega
      have hcopy : ∀ u : Fin C.width,
          CN.evalLayer x (2 * k + 3) ⟨C.width + u.1, lt_of_lt_of_le (by omega) h2W⟩ =
            C.evalLayer x k u := by
        intro u
        have huCN : u.1 < CN.width := lt_of_lt_of_le (by omega) h2W
        have hCuCN : C.width + u.1 < CN.width := lt_of_lt_of_le (by omega) h2W
        have hCuN : C.width + u.1 < (n + 2) ^ (F.deg + 1) := hCNw ▸ hCuCN
        conv_lhs => rw [LayeredCircuit.evalLayer]
        have hgl : CN.gateLayer ⟨2 * k + 2, he1_lt⟩ ⟨C.width + u.1, hCuCN⟩ = .or := by
          change (if (2 * k + 2) % 2 = 0 then LayeredGateKind.or else .and) = .or
          simp [hev1]
        simp only [he1_lt, ↓reduceDIte, hgl]
        change decide (∃ a : Fin CN.width,
          normACEdge F n ⟨2 * k + 2, hCNd ▸ he1_lt⟩ a ⟨C.width + u.1, hCuN⟩ = true ∧
            CN.evalLayer x (2 * k + 2) a = true) = _
        have hedge : ∀ a : Fin CN.width,
            normACEdge F n ⟨2 * k + 2, hCNd ▸ he1_lt⟩ a ⟨C.width + u.1, hCuN⟩ =
              decide (a.1 = u.1) := fun a ↦ by
          dsimp only [normACEdge]
          have hne0 : 2 * k + 2 ≠ 0 := by omega
          have hne1 : 2 * k + 2 ≠ 1 := by omega
          have hlt2 : 2 * k + 2 < 2 * F.depth + 2 := by omega
          have hnotW : ¬(C.width + u.1 < C.width) := by omega
          simp only [hne0, hne1, hlt2, hev1, ↓reduceIte, ↓reduceDIte]
          have h1 : C.width ≤ C.width + u.1 := by omega
          have h2 : C.width + u.1 < 2 * C.width := by omega
          have hsub : C.width + u.1 - C.width = u.1 := by omega
          simp [C, hnotW, h1, h2, hsub]
        simp only [hedge]
        rw [decide_exists_eq u.1 (CN.evalLayer x (2 * k + 2)) huCN, ih' u]
      have hsucc2 : 2 * (k + 1) + 2 = (2 * k + 3) + 1 := by omega
      conv_lhs => rw [hsucc2, LayeredCircuit.evalLayer]
      have hgl2 : CN.gateLayer ⟨2 * k + 3, he2_lt⟩ ⟨w.1, hwCN⟩ = .and := by
        change (if (2 * k + 3) % 2 = 0 then LayeredGateKind.or else .and) = .and
        simp
      have hedge_unfold : ∀ a : Fin CN.width,
          CN.edge ⟨2 * k + 3, he2_lt⟩ a ⟨w.1, hwCN⟩ =
            normACEdge F n ⟨2 * k + 3, hCNd ▸ he2_lt⟩ a ⟨w.1, hwN⟩ := fun _ ↦ rfl
      simp only [he2_lt, ↓reduceDIte, hgl2, hedge_unfold]
      have hstep : C.evalLayer x (k + 1) w =
          match C.gateLayer ⟨k, hkC⟩ w with
          | .and =>
              decide (∀ a : Fin C.width, C.edge ⟨k, hkC⟩ a w = true → C.evalLayer x k a = true)
          | .or =>
              decide (∃ a : Fin C.width, C.edge ⟨k, hkC⟩ a w = true ∧ C.evalLayer x k a = true)
          | .maj =>
              let inputs := (Finset.univ : Finset (Fin C.width)).filter
                (fun a ↦ C.edge ⟨k, hkC⟩ a w = true)
              let ones := inputs.filter (fun a ↦ C.evalLayer x k a = true)
              decide (inputs.card < 2 * ones.card)
          | _ => false := by
        conv_lhs => rw [LayeredCircuit.evalLayer]
        simp only [hkC, ↓reduceDIte]; rfl
      rw [hstep]
      have hwF : w.1 < (F.circ n).width := w.2
      rcases C.hgateLayer ⟨k, hkC⟩ w with hgw | hgw | hgw
      · have hedge2 : ∀ a : Fin CN.width,
            normACEdge F n ⟨2 * k + 3, hCNd ▸ he2_lt⟩ a ⟨w.1, hwN⟩ =
              (decide (C.width ≤ a.1 ∧ a.1 < 2 * C.width) &&
                if ha' : a.1 - C.width < C.width then
                  C.edge ⟨k, hkC⟩ ⟨a.1 - C.width, ha'⟩ w
                else false) := fun a ↦ by
          dsimp only [normACEdge]
          have hne0 : 2 * k + 3 ≠ 0 := by omega
          have hne1 : 2 * k + 3 ≠ 1 := by omega
          have hlt2 : 2 * k + 3 < 2 * F.depth + 2 := by omega
          simp only [hne0, hne1, hlt2, hodd2, ↓reduceIte, ↓reduceDIte, hwF]
          have hkeq : (⟨(2 * k + 3 - 2) / 2, by rw [F.hdepth n]; omega⟩ : Fin C.depth) =
              ⟨k, hkC⟩ := Fin.ext (by dsimp; omega)
          change (if (F.circ n).gateLayer ⟨(2 * k + 3 - 2) / 2, _⟩ ⟨w.1, hwF⟩ = .or then _
            else _) = _
          rw [hkeq]
          have hgw' : (F.circ n).gateLayer ⟨k, hkC⟩ ⟨w.1, hwF⟩ = .and := hgw
          simp [hgw', C]
        simp only [hedge2, hgw, Bool.and_eq_true, decide_eq_true_eq]
        congr 1; apply propext; constructor
        · intro hall u hed
          have huW : u.1 < C.width := u.2
          have hlo : C.width ≤ C.width + u.1 := Nat.le_add_right _ _
          have hu2 : C.width + u.1 < 2 * C.width := by omega
          have h1 := hall ⟨C.width + u.1, lt_of_lt_of_le hu2 h2W⟩
            ⟨⟨hlo, hu2⟩, by
              have hu' : C.width + u.1 - C.width < C.width := by omega
              simp only [hu', ↓reduceDIte]
              convert hed using 2; ext; simp⟩
          rwa [hcopy u] at h1
        · rintro hall a ⟨⟨hlo, hhi⟩, hed⟩
          have hu' : a.1 - C.width < C.width := by omega
          simp only [hu', ↓reduceDIte] at hed
          have h1 := hall ⟨a.1 - C.width, hu'⟩ hed
          have heqa : a = ⟨C.width + (a.1 - C.width), lt_of_lt_of_le (by omega) h2W⟩ := by
            ext; simp; omega
          rw [heqa, hcopy ⟨a.1 - C.width, hu'⟩]; exact h1
      · have hl1_or : CN.evalLayer x (2 * k + 3) ⟨w.1, hwCN⟩ =
            C.evalLayer x (k + 1) w := by
          conv_lhs => rw [LayeredCircuit.evalLayer]
          have hgl1 : CN.gateLayer ⟨2 * k + 2, he1_lt⟩ ⟨w.1, hwCN⟩ = .or := by
            change (if (2 * k + 2) % 2 = 0 then LayeredGateKind.or else .and) = .or
            simp [hev1]
          simp only [he1_lt, ↓reduceDIte, hgl1]
          change decide (∃ a : Fin CN.width,
            normACEdge F n ⟨2 * k + 2, hCNd ▸ he1_lt⟩ a ⟨w.1, hwN⟩ = true ∧
              CN.evalLayer x (2 * k + 2) a = true) = _
          have hedge1 : ∀ a : Fin CN.width,
              normACEdge F n ⟨2 * k + 2, hCNd ▸ he1_lt⟩ a ⟨w.1, hwN⟩ =
                if ha : a.1 < C.width then C.edge ⟨k, hkC⟩ ⟨a.1, ha⟩ w else false := fun a ↦ by
            dsimp only [normACEdge]
            have hne0 : 2 * k + 2 ≠ 0 := by omega
            have hne1 : 2 * k + 2 ≠ 1 := by omega
            have hlt2 : 2 * k + 2 < 2 * F.depth + 2 := by omega
            simp only [hne0, hne1, hlt2, hev1, ↓reduceIte, ↓reduceDIte, hwF]
            have hkeq : (⟨(2 * k + 2 - 2) / 2, by rw [F.hdepth n]; omega⟩ : Fin C.depth) =
                ⟨k, hkC⟩ := Fin.ext (by dsimp; omega)
            change (if (F.circ n).gateLayer ⟨(2 * k + 2 - 2) / 2, _⟩ ⟨w.1, hwF⟩ = .or then
              if hu : a.1 < C.width then (F.circ n).edge _ ⟨a.1, hu⟩ ⟨w.1, hwF⟩ else false
              else false) = _
            rw [hkeq]
            have hgw' : (F.circ n).gateLayer ⟨k, hkC⟩ ⟨w.1, hwF⟩ = .or := hgw
            simp [hgw', C]
          simp only [hedge1]
          rw [hstep, hgw]
          congr 1; apply propext; constructor
          · rintro ⟨a, hae, haev⟩
            by_cases haW : a.1 < C.width
            · simp only [haW, ↓reduceDIte] at hae
              refine ⟨⟨a.1, haW⟩, hae, ?_⟩
              rw [← ih' ⟨a.1, haW⟩]; exact haev
            · simp [haW] at hae
          · rintro ⟨u, hue, huev⟩
            have huW : u.1 < C.width := u.2
            refine ⟨⟨u.1, lt_of_lt_of_le (by omega) h2W⟩, ?_, ?_⟩
            · simp [u.2, hue]
            · rw [ih' u]; exact huev
        have hedge2 : ∀ a : Fin CN.width,
            normACEdge F n ⟨2 * k + 3, hCNd ▸ he2_lt⟩ a ⟨w.1, hwN⟩ =
              decide (a.1 = w.1) := fun a ↦ by
          dsimp only [normACEdge]
          have hne0 : 2 * k + 3 ≠ 0 := by omega
          have hne1 : 2 * k + 3 ≠ 1 := by omega
          have hlt2 : 2 * k + 3 < 2 * F.depth + 2 := by omega
          simp only [hne0, hne1, hlt2, hodd2, ↓reduceIte, ↓reduceDIte, hwF]
          have hkeq : (⟨(2 * k + 3 - 2) / 2, by rw [F.hdepth n]; omega⟩ : Fin C.depth) =
              ⟨k, hkC⟩ := Fin.ext (by dsimp; omega)
          have hgw' : (F.circ n).gateLayer ⟨k, hkC⟩ ⟨w.1, hwF⟩ = .or := hgw
          change (if (F.circ n).gateLayer ⟨(2 * k + 3 - 2) / 2, _⟩ ⟨w.1, hwF⟩ = .or then
            decide (a.1 = w.1) else
              decide ((F.circ n).width ≤ a.1 ∧ a.1 < 2 * (F.circ n).width) &&
                if ha' : a.1 - (F.circ n).width < (F.circ n).width then
                  (F.circ n).edge ⟨(2 * k + 3 - 2) / 2, _⟩ ⟨a.1 - (F.circ n).width, ha'⟩ ⟨w.1, hwF⟩
                else false) = _
          rw [hkeq, hgw']
          simp
        simp only [hedge2, hstep, hgw] at hl1_or ⊢
        rw [decide_forall_eq w.1 (CN.evalLayer x (2 * k + 3)) hwCN, hl1_or]
      · exact absurd hgw (hAC n ⟨k, hkC⟩ w)
  have hfinal : ∀ w : Fin CN.width,
      CN.evalLayer x CN.depth w =
        if h : w.1 < C.outWidth then C.evalLayer x C.depth ⟨w.1, lt_of_lt_of_le h C.hout_le⟩
        else false := by
    intro w
    have hwN : w.1 < (n + 2) ^ (F.deg + 1) := hCNw ▸ w.2
    have he1 : 2 * F.depth + 2 < CN.depth := by rw [hCNd]; omega
    have he2 : 2 * F.depth + 3 < CN.depth := by rw [hCNd]; omega
    have hprev : CN.evalLayer x (2 * F.depth + 3) w =
        if h : w.1 < C.outWidth then C.evalLayer x F.depth ⟨w.1, lt_of_lt_of_le h C.hout_le⟩
        else false := by
      conv_lhs => rw [LayeredCircuit.evalLayer]
      have hgl : CN.gateLayer ⟨2 * F.depth + 2, he1⟩ w = .or := by
        change (if (2 * F.depth + 2) % 2 = 0 then LayeredGateKind.or else .and) = .or
        simp [show (2 * F.depth + 2) % 2 = 0 by omega]
      simp only [he1, ↓reduceDIte, hgl]
      change decide (∃ a : Fin CN.width,
        normACEdge F n ⟨2 * F.depth + 2, hCNd ▸ he1⟩ a ⟨w.1, hwN⟩ = true ∧
          CN.evalLayer x (2 * F.depth + 2) a = true) = _
      have hedge : ∀ a : Fin CN.width,
          normACEdge F n ⟨2 * F.depth + 2, hCNd ▸ he1⟩ a ⟨w.1, hwN⟩ =
            decide (w.1 < C.outWidth ∧ a.1 = w.1) := by
        intro a; dsimp only [normACEdge]
        have hne1 : 2 * F.depth + 2 ≠ 1 := by omega
        simp [hne1, C]
      simp only [hedge]
      by_cases hw : w.1 < C.outWidth
      · simp only [hw, ↓reduceDIte, true_and]
        have hwa : w.1 < C.width := lt_of_lt_of_le hw C.hout_le
        rw [decide_exists_eq w.1 (CN.evalLayer x (2 * F.depth + 2)) w.2,
          hind F.depth le_rfl ⟨w.1, hwa⟩]
      · simp [hw]
    have he2' : 2 * F.depth + 3 < 2 * F.depth + 4 := by omega
    conv_lhs => rw [hCNd, LayeredCircuit.evalLayer]
    have hgl : CN.gateLayer ⟨2 * F.depth + 3, hCNd ▸ he2'⟩ w = .and := by
      change (if (2 * F.depth + 3) % 2 = 0 then LayeredGateKind.or else .and) = .and
      simp
    have hedge_unfold : ∀ a : Fin CN.width,
        CN.edge ⟨2 * F.depth + 3, hCNd ▸ he2'⟩ a w =
          normACEdge F n ⟨2 * F.depth + 3, hCNd ▸ he2'⟩ a ⟨w.1, hwN⟩ := fun _ ↦ rfl
    simp only [he2, ↓reduceDIte, hgl, hedge_unfold]
    have hedge : ∀ a : Fin CN.width,
        normACEdge F n ⟨2 * F.depth + 3, hCNd ▸ he2'⟩ a ⟨w.1, hwN⟩ = decide (a.1 = w.1) := by
      intro a; dsimp only [normACEdge]
      have hne1 : 2 * F.depth + 3 ≠ 1 := by omega
      have hnlt : ¬(2 * F.depth + 3 < 2 * F.depth + 2) := by omega
      simp [hne1, hnlt]
    simp only [hedge]
    rw [decide_forall_eq w.1 (CN.evalLayer x (2 * F.depth + 3)) w.2, hprev, F.hdepth n]
  rw [← hcomp n v hv]
  dsimp only [LayeredCircuit.evalNat, LayeredCircuit.evalOutBit]
  have hout_le : C.outWidth ≤ CN.outWidth := by
    have : CN.outWidth = CN.width := rfl
    rw [this]; exact le_trans C.hout_le (by omega)
  rw [← Finset.sum_subset (Finset.range_mono hout_le)]
  · refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hto : t < (F.circ n).outWidth := Finset.mem_range.mp ht
    have htoC : t < C.outWidth := hto
    have htn : t < CN.outWidth := lt_of_lt_of_le hto hout_le
    have hcn := hfinal ⟨t, htn⟩
    simp only [htoC, ↓reduceDIte] at hcn
    simp only [htn, hto, ↓reduceDIte]
    change (if CN.evalLayer x CN.depth ⟨t, htn⟩ = true then 1 else 0) * 2 ^ t =
      (if C.evalLayer x C.depth ⟨t, lt_of_lt_of_le hto C.hout_le⟩ = true then 1 else 0) * 2 ^ t
    rw [hcn]
  · intro t ht hnot
    rw [Finset.mem_range] at ht hnot
    have hnotC : ¬(t < C.outWidth) := hnot
    have hcn := hfinal ⟨t, ht⟩
    simp only [hnotC, ↓reduceDIte] at hcn
    simp only [ht, ↓reduceDIte]
    have hcn' : CN.evalLayer (encodeArgs n v) CN.depth ⟨t, ht⟩ = false := hcn
    rw [hcn']; simp

/-- Edge predicate for `normalizeTCFam` (`3 * F.depth + 6` layers, cycling `.or, .and, .maj`). -/
@[expose] def normTCEdge {p : ℕ} (F : LayeredCircuitFam p) (n : ℕ)
    (e : Fin (3 * F.depth + 6)) (u w : Fin ((n + 2) ^ (F.deg + 1))) : Bool :=
  let W := (F.circ n).width
  if _he0 : e.1 = 0 then
    if hw : w.1 < W then
      if (F.circ n).gate0 ⟨w.1, hw⟩ = .const false then false else decide (u.1 = w.1)
    else false
  else if _he1 : e.1 = 1 then
    if hw : w.1 < W then
      if (F.circ n).gate0 ⟨w.1, hw⟩ = .const true then false else decide (u.1 = w.1)
    else decide (u.1 = w.1)
  else if _he2 : e.1 = 2 then
    decide (u.1 = w.1)
  else if he : e.1 < 3 * F.depth + 3 then
    let k : ℕ := (e.1 - 3) / 3
    have hk : k < (F.circ n).depth := by rw [F.hdepth n]; omega
    if e.1 % 3 = 0 then
      if hw : w.1 < W then
        if (F.circ n).gateLayer ⟨k, hk⟩ ⟨w.1, hw⟩ = .or then
          if hu : u.1 < W then (F.circ n).edge ⟨k, hk⟩ ⟨u.1, hu⟩ ⟨w.1, hw⟩ else false
        else false
      else decide (W ≤ w.1 ∧ w.1 < 2 * W ∧ u.1 = w.1 - W)
    else if e.1 % 3 = 1 then
      if hw : w.1 < W then
        if (F.circ n).gateLayer ⟨k, hk⟩ ⟨w.1, hw⟩ = .or then decide (u.1 = w.1)
        else if (F.circ n).gateLayer ⟨k, hk⟩ ⟨w.1, hw⟩ = .and then
          decide (W ≤ u.1 ∧ u.1 < 2 * W) &&
            if hu' : u.1 - W < W then (F.circ n).edge ⟨k, hk⟩ ⟨u.1 - W, hu'⟩ ⟨w.1, hw⟩ else false
        else false
      else decide (W ≤ w.1 ∧ w.1 < 2 * W ∧ u.1 = w.1)
    else
      if hw : w.1 < W then
        if (F.circ n).gateLayer ⟨k, hk⟩ ⟨w.1, hw⟩ = .maj then
          decide (W ≤ u.1 ∧ u.1 < 2 * W) &&
            if hu' : u.1 - W < W then (F.circ n).edge ⟨k, hk⟩ ⟨u.1 - W, hu'⟩ ⟨w.1, hw⟩ else false
        else decide (u.1 = w.1)
      else false
  else if e.1 = 3 * F.depth + 3 then
    decide (w.1 < (F.circ n).outWidth ∧ u.1 = w.1)
  else decide (u.1 = w.1)

/-- Normalize any `LayeredCircuitFam p` (with `.maj` gates) into strict Section 3.4.2 normal form.
-/
@[expose] def normalizeTCFam {p : ℕ} (F : LayeredCircuitFam p) : LayeredCircuitFam p where
  depth := 3 * F.depth + 6
  deg := F.deg + 1
  circ n :=
    { depth := 3 * F.depth + 6
      width := (n + 2) ^ (F.deg + 1)
      outWidth := (n + 2) ^ (F.deg + 1)
      hout_le := le_rfl
      gate0 := normGate0 F n
      hgate0 a := (normGate0_spec F n a).1
      gateLayer e _ := if e.1 % 3 = 0 then .or else if e.1 % 3 = 1 then .and else .maj
      hgateLayer e _ := by split_ifs <;> simp
      edge := normTCEdge F n }
  hdepth _ := rfl
  hwidth _ := rfl

theorem normalizeTCFam_isStrictNormal {p : ℕ} (F : LayeredCircuitFam p) :
    (normalizeTCFam F).IsStrictTCNormalForm := by
  refine ⟨fun n ↦ ⟨by dsimp [normalizeTCFam]; omega, fun e a ↦ ?_⟩, ?_, fun _ ↦ rfl⟩
  · dsimp only [normalizeTCFam]; split_ifs <;> rfl
  · intro n a; exact (normGate0_spec F n a).2.1

theorem normalizeTCFam_noConstFalse_pos {p : ℕ} (F : LayeredCircuitFam p)
    {n : ℕ} (hpn : 0 < p * n) (a : Fin ((normalizeTCFam F).circ n).width) (val : Bool) :
    ((normalizeTCFam F).circ n).gate0 a ≠ .const val :=
  (normGate0_spec F n a).2.2 hpn val

private theorem decide_maj_single {α : Type*} [Fintype α] [DecidableEq α]
    (u : α) (f : α → Bool) :
    decide (({a : α | decide (a = u) = true} : Finset α).card <
      2 * (({a : α | decide (a = u) = true} : Finset α).filter (fun a ↦ f a = true)).card) =
      f u := by
  have h1 : (Finset.univ.filter fun a : α ↦ decide (a = u) = true) = {u} := by
    ext a; simp
  change decide ((Finset.univ.filter fun a : α ↦ decide (a = u) = true).card <
    2 * ((Finset.univ.filter fun a : α ↦ decide (a = u) = true).filter
      (fun a ↦ f a = true)).card) = f u
  rw [h1, Finset.card_singleton]
  cases hf : f u <;> simp [Finset.filter_singleton, hf]

theorem normalizeTCFam_computes {p : ℕ} (F : LayeredCircuitFam p)
    {f : (Fin p → ℕ) → ℕ} (hcomp : F.Computes f) : (normalizeTCFam F).Computes f := by
  intro n v hv
  set C := F.circ n
  set CN := (normalizeTCFam F).circ n
  let x := encodeArgs n v
  have h2W : 2 * C.width ≤ CN.width := by
    dsimp only [C, CN, normalizeTCFam]; rw [F.hwidth n]; exact two_mul_width_le_succ_deg n F.deg
  have hCNw : CN.width = (n + 2) ^ (F.deg + 1) := rfl
  have hCNd : CN.depth = 3 * F.depth + 6 := rfl
  have hlayer3 : ∀ w : Fin C.width,
      CN.evalLayer x 3 ⟨w.1, lt_of_lt_of_le (by omega) h2W⟩ = C.evalLayer x 0 w := by
    intro w
    have hwCN : w.1 < CN.width := lt_of_lt_of_le (by omega) h2W
    have hwN : w.1 < (n + 2) ^ (F.deg + 1) := hCNw ▸ hwCN
    have h0D : 0 < CN.depth := by rw [hCNd]; omega
    have h1D : 1 < CN.depth := by rw [hCNd]; omega
    have h2D : 2 < CN.depth := by rw [hCNd]; omega
    have hl1 : CN.evalLayer x 1 ⟨w.1, hwCN⟩ =
        if C.gate0 w = .const false then false else CN.evalLayer x 0 ⟨w.1, hwCN⟩ := by
      conv_lhs => rw [LayeredCircuit.evalLayer]
      have hgl1 : CN.gateLayer ⟨0, h0D⟩ ⟨w.1, hwCN⟩ = .or := rfl
      simp only [h0D, ↓reduceDIte, hgl1]
      change decide (∃ a : Fin CN.width,
        normTCEdge F n ⟨0, hCNd ▸ h0D⟩ a ⟨w.1, hwN⟩ = true ∧ CN.evalLayer x 0 a = true) = _
      have hedge : ∀ a : Fin CN.width,
          normTCEdge F n ⟨0, hCNd ▸ h0D⟩ a ⟨w.1, hwN⟩ =
            if C.gate0 w = .const false then false else decide (a.1 = w.1) := fun a ↦ by
        dsimp only [normTCEdge, C]; simp
      simp only [hedge]
      by_cases hcf : C.gate0 w = .const false
      · simp [hcf]
      · simp only [hcf, ↓reduceIte]
        exact decide_exists_eq w.1 (CN.evalLayer x 0) hwCN
    have hl2 : CN.evalLayer x 2 ⟨w.1, hwCN⟩ = C.evalLayer x 0 w := by
      conv_lhs => rw [LayeredCircuit.evalLayer]
      have hgl2 : CN.gateLayer ⟨1, h1D⟩ ⟨w.1, hwCN⟩ = .and := by
        change (if 1 % 3 = 0 then LayeredGateKind.or else if 1 % 3 = 1 then .and else .maj) = .and
        simp
      simp only [h1D, ↓reduceDIte, hgl2]
      change decide (∀ a : Fin CN.width,
        normTCEdge F n ⟨1, hCNd ▸ h1D⟩ a ⟨w.1, hwN⟩ = true → CN.evalLayer x 1 a = true) = _
      have hedge : ∀ a : Fin CN.width,
          normTCEdge F n ⟨1, hCNd ▸ h1D⟩ a ⟨w.1, hwN⟩ =
            if C.gate0 w = .const true then false else decide (a.1 = w.1) := fun a ↦ by
        dsimp only [normTCEdge, C]; simp
      simp only [hedge]
      by_cases hct : C.gate0 w = .const true
      · simp [hct, LayeredCircuit.evalLayer, C]
      · simp only [hct, ↓reduceIte]
        have hl1eq : CN.evalLayer x 1 ⟨w.1, hwCN⟩ = C.evalLayer x 0 w := by
          rw [hl1]
          by_cases hcf : C.gate0 w = .const false
          · simp [hcf, LayeredCircuit.evalLayer, C]
          · simp only [hcf, ↓reduceIte]
            dsimp only [LayeredCircuit.evalLayer, CN, normalizeTCFam, normGate0]
            rcases C.hgate0 w with ⟨pos, hpos, hgk | hgk⟩ | ⟨val, hgk⟩
            · have hpn : 0 < p * n := Nat.lt_of_le_of_lt (Nat.zero_le pos) hpos
              simp [hpn, w.2, hgk, hpos, C]
            · have hpn : 0 < p * n := Nat.lt_of_le_of_lt (Nat.zero_le pos) hpos
              simp [hpn, w.2, hgk, hpos, C]
            · cases val
              · exact absurd hgk hcf
              · exact absurd hgk hct
        rw [← hl1eq]
        exact decide_forall_eq w.1 (CN.evalLayer x 1) hwCN
    conv_lhs => rw [LayeredCircuit.evalLayer]
    have hgl3 : CN.gateLayer ⟨2, h2D⟩ ⟨w.1, hwCN⟩ = .maj := by
      change (if 2 % 3 = 0 then LayeredGateKind.or else if 2 % 3 = 1 then .and else .maj) = .maj
      simp
    have hedge_unfold : ∀ a : Fin CN.width,
        CN.edge ⟨2, h2D⟩ a ⟨w.1, hwCN⟩ = normTCEdge F n ⟨2, hCNd ▸ h2D⟩ a ⟨w.1, hwN⟩ := fun _ ↦ rfl
    simp only [h2D, ↓reduceDIte, hgl3, hedge_unfold]
    have hedge3 : ∀ a : Fin CN.width,
        normTCEdge F n ⟨2, hCNd ▸ h2D⟩ a ⟨w.1, hwN⟩ = decide (a = ⟨w.1, hwCN⟩) := fun a ↦ by
      dsimp only [normTCEdge]
      change decide (a.1 = w.1) = decide (a = ⟨w.1, hwCN⟩)
      congr 1; exact propext (@Fin.ext_iff _ a ⟨w.1, hwCN⟩).symm
    simp only [hedge3]
    rw [← hl2]
    exact decide_maj_single ⟨w.1, hwCN⟩ (CN.evalLayer x 2)
  have hind : ∀ k ≤ F.depth, ∀ w : Fin C.width,
      CN.evalLayer x (3 * k + 3) ⟨w.1, lt_of_lt_of_le (by omega) h2W⟩ = C.evalLayer x k w := by
    intro k
    induction k with
    | zero => exact fun _ w ↦ hlayer3 w
    | succ k ih =>
      intro hk w
      have hwCN : w.1 < CN.width := lt_of_lt_of_le (by omega) h2W
      have hwN : w.1 < (n + 2) ^ (F.deg + 1) := hCNw ▸ hwCN
      have hk_le : k ≤ F.depth := by omega
      have ih' := ih hk_le
      have hkC : k < C.depth := (F.hdepth n).symm ▸ hk
      have he1_lt : 3 * k + 3 < CN.depth := by rw [hCNd]; omega
      have he2_lt : 3 * k + 4 < CN.depth := by rw [hCNd]; omega
      have he3_lt : 3 * k + 5 < CN.depth := by rw [hCNd]; omega
      have hm1 : (3 * k + 3) % 3 = 0 := by omega
      have hm2 : (3 * k + 4) % 3 = 1 := by omega
      have hm3 : (3 * k + 5) % 3 = 2 := by omega
      have hcopy1 : ∀ u : Fin C.width,
          CN.evalLayer x (3 * k + 4) ⟨C.width + u.1, lt_of_lt_of_le (by omega) h2W⟩ =
            C.evalLayer x k u := by
        intro u
        have huCN : u.1 < CN.width := lt_of_lt_of_le (by omega) h2W
        have hCuCN : C.width + u.1 < CN.width := lt_of_lt_of_le (by omega) h2W
        have hCuN : C.width + u.1 < (n + 2) ^ (F.deg + 1) := hCNw ▸ hCuCN
        conv_lhs => rw [LayeredCircuit.evalLayer]
        have hgl : CN.gateLayer ⟨3 * k + 3, he1_lt⟩ ⟨C.width + u.1, hCuCN⟩ = .or := by
          change (if (3 * k + 3) % 3 = 0 then LayeredGateKind.or
            else if (3 * k + 3) % 3 = 1 then .and else .maj) = .or
          simp [hm1]
        simp only [he1_lt, ↓reduceDIte, hgl]
        change decide (∃ a : Fin CN.width,
          normTCEdge F n ⟨3 * k + 3, hCNd ▸ he1_lt⟩ a ⟨C.width + u.1, hCuN⟩ = true ∧
            CN.evalLayer x (3 * k + 3) a = true) = _
        have hedge : ∀ a : Fin CN.width,
            normTCEdge F n ⟨3 * k + 3, hCNd ▸ he1_lt⟩ a ⟨C.width + u.1, hCuN⟩ =
              decide (a.1 = u.1) := fun a ↦ by
          dsimp only [normTCEdge]
          have hne0 : 3 * k + 3 ≠ 0 := by omega
          have hne1 : 3 * k + 3 ≠ 1 := by omega
          have hne2 : 3 * k + 3 ≠ 2 := by omega
          have hlt2 : 3 * k + 3 < 3 * F.depth + 3 := by omega
          have hnotW : ¬(C.width + u.1 < C.width) := by omega
          simp only [hne0, hne1, hne2, hlt2, hm1, ↓reduceIte, ↓reduceDIte]
          have h1 : C.width ≤ C.width + u.1 := by omega
          have h2 : C.width + u.1 < 2 * C.width := by omega
          have hsub : C.width + u.1 - C.width = u.1 := by omega
          simp [C, hnotW, h1, h2, hsub]
        simp only [hedge]
        rw [decide_exists_eq u.1 (CN.evalLayer x (3 * k + 3)) huCN, ih' u]
      have hcopy2 : ∀ u : Fin C.width,
          CN.evalLayer x (3 * k + 5) ⟨C.width + u.1, lt_of_lt_of_le (by omega) h2W⟩ =
            C.evalLayer x k u := by
        intro u
        have hCuCN : C.width + u.1 < CN.width := lt_of_lt_of_le (by omega) h2W
        have hCuN : C.width + u.1 < (n + 2) ^ (F.deg + 1) := hCNw ▸ hCuCN
        conv_lhs => rw [LayeredCircuit.evalLayer]
        have hgl : CN.gateLayer ⟨3 * k + 4, he2_lt⟩ ⟨C.width + u.1, hCuCN⟩ = .and := by
          change (if (3 * k + 4) % 3 = 0 then LayeredGateKind.or
            else if (3 * k + 4) % 3 = 1 then .and else .maj) = .and
          simp [hm2]
        simp only [he2_lt, ↓reduceDIte, hgl]
        change decide (∀ a : Fin CN.width,
          normTCEdge F n ⟨3 * k + 4, hCNd ▸ he2_lt⟩ a ⟨C.width + u.1, hCuN⟩ = true →
            CN.evalLayer x (3 * k + 4) a = true) = _
        have hedge : ∀ a : Fin CN.width,
            normTCEdge F n ⟨3 * k + 4, hCNd ▸ he2_lt⟩ a ⟨C.width + u.1, hCuN⟩ =
              decide (a.1 = C.width + u.1) := fun a ↦ by
          dsimp only [normTCEdge]
          have hne0 : 3 * k + 4 ≠ 0 := by omega
          have hne1 : 3 * k + 4 ≠ 1 := by omega
          have hne2 : 3 * k + 4 ≠ 2 := by omega
          have hlt2 : 3 * k + 4 < 3 * F.depth + 3 := by omega
          have hnotW : ¬(C.width + u.1 < C.width) := by omega
          simp only [hne0, hne1, hne2, hlt2, hm2, ↓reduceIte, ↓reduceDIte]
          have h1 : C.width ≤ C.width + u.1 := by omega
          have h2 : C.width + u.1 < 2 * C.width := by omega
          simp [C, hnotW, h1, h2]
        simp only [hedge]
        rw [decide_forall_eq (C.width + u.1) (CN.evalLayer x (3 * k + 4)) hCuCN, hcopy1 u]
      have hstep : C.evalLayer x (k + 1) w =
          match C.gateLayer ⟨k, hkC⟩ w with
          | .and =>
              decide (∀ a : Fin C.width, C.edge ⟨k, hkC⟩ a w = true → C.evalLayer x k a = true)
          | .or =>
              decide (∃ a : Fin C.width, C.edge ⟨k, hkC⟩ a w = true ∧ C.evalLayer x k a = true)
          | .maj =>
              let inputs := (Finset.univ : Finset (Fin C.width)).filter
                (fun a ↦ C.edge ⟨k, hkC⟩ a w = true)
              let ones := inputs.filter (fun a ↦ C.evalLayer x k a = true)
              decide (inputs.card < 2 * ones.card)
          | _ => false := by
        conv_lhs => rw [LayeredCircuit.evalLayer]
        simp only [hkC, ↓reduceDIte]; rfl
      rw [hstep]
      have hwF : w.1 < (F.circ n).width := w.2
      have hsucc3 : 3 * (k + 1) + 3 = (3 * k + 5) + 1 := by omega
      rcases C.hgateLayer ⟨k, hkC⟩ w with hgw | hgw | hgw
      · have hl2_and : CN.evalLayer x (3 * k + 5) ⟨w.1, hwCN⟩ =
            C.evalLayer x (k + 1) w := by
          conv_lhs => rw [LayeredCircuit.evalLayer]
          have hgl2 : CN.gateLayer ⟨3 * k + 4, he2_lt⟩ ⟨w.1, hwCN⟩ = .and := by
            change (if (3 * k + 4) % 3 = 0 then LayeredGateKind.or
              else if (3 * k + 4) % 3 = 1 then .and else .maj) = .and
            simp [hm2]
          simp only [he2_lt, ↓reduceDIte, hgl2]
          change decide (∀ a : Fin CN.width,
            normTCEdge F n ⟨3 * k + 4, hCNd ▸ he2_lt⟩ a ⟨w.1, hwN⟩ = true →
              CN.evalLayer x (3 * k + 4) a = true) = _
          have hedge2 : ∀ a : Fin CN.width,
              normTCEdge F n ⟨3 * k + 4, hCNd ▸ he2_lt⟩ a ⟨w.1, hwN⟩ =
                (decide (C.width ≤ a.1 ∧ a.1 < 2 * C.width) &&
                  if ha' : a.1 - C.width < C.width then
                    C.edge ⟨k, hkC⟩ ⟨a.1 - C.width, ha'⟩ w
                  else false) := fun a ↦ by
            dsimp only [normTCEdge]
            have hne0 : 3 * k + 4 ≠ 0 := by omega
            have hne1 : 3 * k + 4 ≠ 1 := by omega
            have hne2 : 3 * k + 4 ≠ 2 := by omega
            have hlt2 : 3 * k + 4 < 3 * F.depth + 3 := by omega
            simp only [hne0, hne1, hne2, hlt2, hm2, ↓reduceIte, ↓reduceDIte, hwF]
            have hkeq : (⟨(3 * k + 4 - 3) / 3, by rw [F.hdepth n]; omega⟩ : Fin C.depth) =
                ⟨k, hkC⟩ := Fin.ext (by dsimp; omega)
            have hgw' : (F.circ n).gateLayer ⟨k, hkC⟩ ⟨w.1, hwF⟩ = .and := hgw
            change (if (F.circ n).gateLayer ⟨(3 * k + 4 - 3) / 3, _⟩ ⟨w.1, hwF⟩ = .or then
              decide (a.1 = w.1)
              else if (F.circ n).gateLayer _ ⟨w.1, hwF⟩ = .and then
                decide ((F.circ n).width ≤ a.1 ∧ a.1 < 2 * (F.circ n).width) &&
                  if hu' : a.1 - (F.circ n).width < (F.circ n).width then
                    (F.circ n).edge _ ⟨a.1 - (F.circ n).width, hu'⟩ ⟨w.1, hwF⟩
                  else false
              else false) = _
            rw [hkeq]
            simp [hgw', C]
          simp only [hedge2, hstep, hgw, Bool.and_eq_true, decide_eq_true_eq]
          congr 1; apply propext; constructor
          · intro hall u hed
            have huW : u.1 < C.width := u.2
            have hlo : C.width ≤ C.width + u.1 := Nat.le_add_right _ _
            have hu2 : C.width + u.1 < 2 * C.width := by omega
            have h1 := hall ⟨C.width + u.1, lt_of_lt_of_le hu2 h2W⟩
              ⟨⟨hlo, hu2⟩, by
                have hu' : C.width + u.1 - C.width < C.width := by omega
                simp only [hu', ↓reduceDIte]
                convert hed using 2; ext; simp⟩
            rwa [hcopy1 u] at h1
          · rintro hall a ⟨⟨hlo, hhi⟩, hed⟩
            have hu' : a.1 - C.width < C.width := by omega
            simp only [hu', ↓reduceDIte] at hed
            have h1 := hall ⟨a.1 - C.width, hu'⟩ hed
            have heqa : a = ⟨C.width + (a.1 - C.width), lt_of_lt_of_le (by omega) h2W⟩ := by
              ext; simp; omega
            rw [heqa, hcopy1 ⟨a.1 - C.width, hu'⟩]; exact h1
        conv_lhs => rw [hsucc3, LayeredCircuit.evalLayer]
        have hgl3 : CN.gateLayer ⟨3 * k + 5, he3_lt⟩ ⟨w.1, hwCN⟩ = .maj := by
          change (if (3 * k + 5) % 3 = 0 then LayeredGateKind.or
            else if (3 * k + 5) % 3 = 1 then .and else .maj) = .maj
          simp [hm3]
        have hedge3_unfold : ∀ a : Fin CN.width,
            CN.edge ⟨3 * k + 5, he3_lt⟩ a ⟨w.1, hwCN⟩ =
              normTCEdge F n ⟨3 * k + 5, hCNd ▸ he3_lt⟩ a ⟨w.1, hwN⟩ := fun _ ↦ rfl
        simp only [he3_lt, ↓reduceDIte, hgl3, hedge3_unfold]
        have hedge3 : ∀ a : Fin CN.width,
            normTCEdge F n ⟨3 * k + 5, hCNd ▸ he3_lt⟩ a ⟨w.1, hwN⟩ =
              decide (a = ⟨w.1, hwCN⟩) := by
          intro a; dsimp only [normTCEdge]
          have hne0 : 3 * k + 5 ≠ 0 := by omega
          have hne1 : 3 * k + 5 ≠ 1 := by omega
          have hne2 : 3 * k + 5 ≠ 2 := by omega
          have hlt2 : 3 * k + 5 < 3 * F.depth + 3 := by omega
          simp only [hne0, hne1, hne2, hlt2, hm3, ↓reduceDIte, hwF]
          have hkeq : (⟨(3 * k + 5 - 3) / 3, by rw [F.hdepth n]; omega⟩ : Fin C.depth) =
              ⟨k, hkC⟩ := Fin.ext (by dsimp; omega)
          have hgw' : (F.circ n).gateLayer ⟨k, hkC⟩ w = .maj ↔ False := by
            rw [hgw]; exact ⟨fun h ↦ LayeredGateKind.noConfusion h, False.elim⟩
          change (if (F.circ n).gateLayer ⟨(3 * k + 5 - 3) / 3, _⟩ ⟨w.1, hwF⟩ = .maj then
            decide ((F.circ n).width ≤ a.1 ∧ a.1 < 2 * (F.circ n).width) &&
              if hu' : a.1 - (F.circ n).width < (F.circ n).width then
                (F.circ n).edge _ ⟨a.1 - (F.circ n).width, hu'⟩ ⟨w.1, hwF⟩
              else false
            else decide (a.1 = w.1)) = _
          rw [hkeq]
          simp [hgw', @Fin.ext_iff _ a ⟨w.1, hwCN⟩]
        simp only [hedge3]
        rw [decide_maj_single ⟨w.1, hwCN⟩ (CN.evalLayer x (3 * k + 5)),
          hl2_and, hstep]
      · have hl1_or : CN.evalLayer x (3 * k + 4) ⟨w.1, hwCN⟩ =
            C.evalLayer x (k + 1) w := by
          conv_lhs => rw [LayeredCircuit.evalLayer]
          have hgl : CN.gateLayer ⟨3 * k + 3, he1_lt⟩ ⟨w.1, hwCN⟩ = .or := by
            change (if (3 * k + 3) % 3 = 0 then LayeredGateKind.or
              else if (3 * k + 3) % 3 = 1 then .and else .maj) = .or
            simp [hm1]
          simp only [he1_lt, ↓reduceDIte, hgl]
          change decide (∃ a : Fin CN.width,
            normTCEdge F n ⟨3 * k + 3, hCNd ▸ he1_lt⟩ a ⟨w.1, hwN⟩ = true ∧
              CN.evalLayer x (3 * k + 3) a = true) = _
          have hedge1 : ∀ a : Fin CN.width,
              normTCEdge F n ⟨3 * k + 3, hCNd ▸ he1_lt⟩ a ⟨w.1, hwN⟩ =
                if ha : a.1 < C.width then C.edge ⟨k, hkC⟩ ⟨a.1, ha⟩ w else false := fun a ↦ by
            dsimp only [normTCEdge]
            have hne0 : 3 * k + 3 ≠ 0 := by omega
            have hne1 : 3 * k + 3 ≠ 1 := by omega
            have hne2 : 3 * k + 3 ≠ 2 := by omega
            have hlt2 : 3 * k + 3 < 3 * F.depth + 3 := by omega
            simp only [hne0, hne1, hne2, hlt2, hm1, ↓reduceIte, ↓reduceDIte, hwF]
            have hkeq : (⟨(3 * k + 3 - 3) / 3, by rw [F.hdepth n]; omega⟩ : Fin C.depth) =
                ⟨k, hkC⟩ := Fin.ext (by dsimp; omega)
            change (if (F.circ n).gateLayer ⟨(3 * k + 3 - 3) / 3, _⟩ ⟨w.1, hwF⟩ = .or then
              if hu : a.1 < C.width then (F.circ n).edge _ ⟨a.1, hu⟩ ⟨w.1, hwF⟩ else false
              else false) = _
            rw [hkeq]
            have hgw' : (F.circ n).gateLayer ⟨k, hkC⟩ ⟨w.1, hwF⟩ = .or := hgw
            simp [hgw', C]
          simp only [hedge1]
          rw [hstep, hgw]
          congr 1; apply propext; constructor
          · rintro ⟨a, hae, haev⟩
            by_cases haW : a.1 < C.width
            · simp only [haW, ↓reduceDIte] at hae
              refine ⟨⟨a.1, haW⟩, hae, ?_⟩
              rw [← ih' ⟨a.1, haW⟩]; exact haev
            · simp [haW] at hae
          · rintro ⟨u, hue, huev⟩
            have huW : u.1 < C.width := u.2
            refine ⟨⟨u.1, lt_of_lt_of_le (by omega) h2W⟩, ?_, ?_⟩
            · simp [u.2, hue]
            · rw [ih' u]; exact huev
        have hl2_or : CN.evalLayer x (3 * k + 5) ⟨w.1, hwCN⟩ =
            CN.evalLayer x (3 * k + 4) ⟨w.1, hwCN⟩ := by
          conv_lhs => rw [LayeredCircuit.evalLayer]
          have hgl : CN.gateLayer ⟨3 * k + 4, he2_lt⟩ ⟨w.1, hwCN⟩ = .and := by
            change (if (3 * k + 4) % 3 = 0 then LayeredGateKind.or
              else if (3 * k + 4) % 3 = 1 then .and else .maj) = .and
            simp [hm2]
          simp only [he2_lt, ↓reduceDIte, hgl]
          change decide (∀ a : Fin CN.width,
            normTCEdge F n ⟨3 * k + 4, hCNd ▸ he2_lt⟩ a ⟨w.1, hwN⟩ = true →
              CN.evalLayer x (3 * k + 4) a = true) = _
          have hedge2 : ∀ a : Fin CN.width,
              normTCEdge F n ⟨3 * k + 4, hCNd ▸ he2_lt⟩ a ⟨w.1, hwN⟩ =
                decide (a.1 = w.1) := by
            intro a; dsimp only [normTCEdge]
            have hne0 : 3 * k + 4 ≠ 0 := by omega
            have hne1 : 3 * k + 4 ≠ 1 := by omega
            have hne2 : 3 * k + 4 ≠ 2 := by omega
            have hlt2 : 3 * k + 4 < 3 * F.depth + 3 := by omega
            simp only [hne0, hne1, hne2, hlt2, hm2, ↓reduceIte, ↓reduceDIte, hwF]
            have hkeq : (⟨(3 * k + 4 - 3) / 3, by rw [F.hdepth n]; omega⟩ : Fin C.depth) =
                ⟨k, hkC⟩ := Fin.ext (by dsimp; omega)
            have hgw' : (F.circ n).gateLayer ⟨k, hkC⟩ ⟨w.1, hwF⟩ = .or := hgw
            change (if (F.circ n).gateLayer ⟨(3 * k + 4 - 3) / 3, _⟩ ⟨w.1, hwF⟩ = .or then
              decide (a.1 = w.1) else
                if (F.circ n).gateLayer _ ⟨w.1, hwF⟩ = .and then
                  decide ((F.circ n).width ≤ a.1 ∧ a.1 < 2 * (F.circ n).width) &&
                    if hu' : a.1 - (F.circ n).width < (F.circ n).width then
                      (F.circ n).edge _ ⟨a.1 - (F.circ n).width, hu'⟩ ⟨w.1, hwF⟩
                    else false
                else false) = _
            rw [hkeq, hgw']; simp
          simp only [hedge2]
          exact decide_forall_eq w.1 (CN.evalLayer x (3 * k + 4)) hwCN
        conv_lhs => rw [hsucc3, LayeredCircuit.evalLayer]
        have hgl3 : CN.gateLayer ⟨3 * k + 5, he3_lt⟩ ⟨w.1, hwCN⟩ = .maj := by
          change (if (3 * k + 5) % 3 = 0 then LayeredGateKind.or
            else if (3 * k + 5) % 3 = 1 then .and else .maj) = .maj
          simp [hm3]
        have hedge3_unfold : ∀ a : Fin CN.width,
            CN.edge ⟨3 * k + 5, he3_lt⟩ a ⟨w.1, hwCN⟩ =
              normTCEdge F n ⟨3 * k + 5, hCNd ▸ he3_lt⟩ a ⟨w.1, hwN⟩ := fun _ ↦ rfl
        simp only [he3_lt, ↓reduceDIte, hgl3, hedge3_unfold]
        have hedge3 : ∀ a : Fin CN.width,
            normTCEdge F n ⟨3 * k + 5, hCNd ▸ he3_lt⟩ a ⟨w.1, hwN⟩ =
              decide (a = ⟨w.1, hwCN⟩) := by
          intro a; dsimp only [normTCEdge]
          have hne0 : 3 * k + 5 ≠ 0 := by omega
          have hne1 : 3 * k + 5 ≠ 1 := by omega
          have hne2 : 3 * k + 5 ≠ 2 := by omega
          have hlt2 : 3 * k + 5 < 3 * F.depth + 3 := by omega
          simp only [hne0, hne1, hne2, hlt2, hm3, ↓reduceDIte, hwF]
          have hkeq : (⟨(3 * k + 5 - 3) / 3, by rw [F.hdepth n]; omega⟩ : Fin C.depth) =
              ⟨k, hkC⟩ := Fin.ext (by dsimp; omega)
          have hgw' : (F.circ n).gateLayer ⟨k, hkC⟩ w = .maj ↔ False := by
            rw [hgw]; exact ⟨fun h ↦ LayeredGateKind.noConfusion h, False.elim⟩
          change (if (F.circ n).gateLayer ⟨(3 * k + 5 - 3) / 3, _⟩ ⟨w.1, hwF⟩ = .maj then
            decide ((F.circ n).width ≤ a.1 ∧ a.1 < 2 * (F.circ n).width) &&
              if hu' : a.1 - (F.circ n).width < (F.circ n).width then
                (F.circ n).edge _ ⟨a.1 - (F.circ n).width, hu'⟩ ⟨w.1, hwF⟩
              else false
            else decide (a.1 = w.1)) = _
          rw [hkeq]
          simp [hgw', @Fin.ext_iff _ a ⟨w.1, hwCN⟩]
        simp only [hedge3]
        rw [decide_maj_single ⟨w.1, hwCN⟩ (CN.evalLayer x (3 * k + 5)),
          hl2_or, hl1_or, hstep]
      · conv_lhs => rw [hsucc3, LayeredCircuit.evalLayer]
        have hgl3 : CN.gateLayer ⟨3 * k + 5, he3_lt⟩ ⟨w.1, hwCN⟩ = .maj := by
          change (if (3 * k + 5) % 3 = 0 then LayeredGateKind.or
            else if (3 * k + 5) % 3 = 1 then .and else .maj) = .maj
          simp [hm3]
        have hedge3_unfold : ∀ a : Fin CN.width,
            CN.edge ⟨3 * k + 5, he3_lt⟩ a ⟨w.1, hwCN⟩ =
              normTCEdge F n ⟨3 * k + 5, hCNd ▸ he3_lt⟩ a ⟨w.1, hwN⟩ := fun _ ↦ rfl
        simp only [he3_lt, ↓reduceDIte, hgl3, hedge3_unfold]
        have hedge3 : ∀ a : Fin CN.width,
            normTCEdge F n ⟨3 * k + 5, hCNd ▸ he3_lt⟩ a ⟨w.1, hwN⟩ =
              (decide (C.width ≤ a.1 ∧ a.1 < 2 * C.width) &&
                if ha' : a.1 - C.width < C.width then
                  C.edge ⟨k, hkC⟩ ⟨a.1 - C.width, ha'⟩ w
                else false) := fun a ↦ by
          dsimp only [normTCEdge]
          have hne0 : 3 * k + 5 ≠ 0 := by omega
          have hne1 : 3 * k + 5 ≠ 1 := by omega
          have hne2 : 3 * k + 5 ≠ 2 := by omega
          have hlt2 : 3 * k + 5 < 3 * F.depth + 3 := by omega
          simp only [hne0, hne1, hne2, hlt2, hm3, ↓reduceDIte, hwF]
          have hkeq : (⟨(3 * k + 5 - 3) / 3, by rw [F.hdepth n]; omega⟩ : Fin C.depth) =
              ⟨k, hkC⟩ := Fin.ext (by dsimp; omega)
          change (if (F.circ n).gateLayer ⟨(3 * k + 5 - 3) / 3, _⟩ ⟨w.1, hwF⟩ = .maj then
            decide ((F.circ n).width ≤ a.1 ∧ a.1 < 2 * (F.circ n).width) &&
              if hu' : a.1 - (F.circ n).width < (F.circ n).width then
                (F.circ n).edge _ ⟨a.1 - (F.circ n).width, hu'⟩ ⟨w.1, hwF⟩
              else false
            else decide (a.1 = w.1)) = _
          rw [hkeq]
          have hgw' : (F.circ n).gateLayer ⟨k, hkC⟩ ⟨w.1, hwF⟩ = .maj := hgw
          simp [hgw', C]
        simp only [hgw]
        let embed : Fin C.width ↪ Fin CN.width :=
          ⟨fun u ↦ ⟨C.width + u.1,
            by have huW := u.2; exact lt_of_lt_of_le (by omega) h2W⟩,
           fun u₁ u₂ h ↦ Fin.ext (by
             have hval : C.width + u₁.1 = C.width + u₂.1 := congrArg Fin.val h
             omega)⟩
        let S₀ : Finset (Fin C.width) := Finset.univ.filter fun u ↦ C.edge ⟨k, hkC⟩ u w = true
        let S₁ : Finset (Fin CN.width) := Finset.univ.filter
          fun a ↦ normTCEdge F n ⟨3 * k + 5, hCNd ▸ he3_lt⟩ a ⟨w.1, hwN⟩ = true
        have hS₁_map : S₁ = S₀.map embed := by
          ext a
          rw [Finset.mem_filter, Finset.mem_map, hedge3 a]
          simp only [Finset.mem_univ, true_and, Bool.and_eq_true, decide_eq_true_eq, S₀,
            Finset.mem_filter]
          constructor
          · rintro ⟨⟨hlo, hhi⟩, hed⟩
            have hu' : a.1 - C.width < C.width := by omega
            simp only [hu', ↓reduceDIte] at hed
            exact ⟨⟨a.1 - C.width, hu'⟩, hed,
              Fin.ext (by change C.width + (a.1 - C.width) = a.1; omega)⟩
          · rintro ⟨u, hed, rfl⟩
            have huW : u.1 < C.width := u.2
            have hlo : C.width ≤ C.width + u.1 := Nat.le_add_right _ _
            have hu2 : C.width + u.1 < 2 * C.width := by omega
            have hmem1 : (embed u).1 = C.width + u.1 := rfl
            rw [hmem1]
            refine ⟨⟨hlo, hu2⟩, ?_⟩
            have hu' : C.width + u.1 - C.width < C.width := by omega
            simp only [hu', ↓reduceDIte]
            convert hed using 2; ext; simp
        let T₀ : Finset (Fin C.width) := S₀.filter fun u ↦ C.evalLayer x k u = true
        let T₁ : Finset (Fin CN.width) := S₁.filter
          fun a ↦ CN.evalLayer x (3 * k + 5) a = true
        have hT₁_map : T₁ = T₀.map embed := by
          ext a
          simp only [T₁, T₀, Finset.mem_filter, Finset.mem_map, hS₁_map]
          constructor
          · rintro ⟨⟨u, hu, rfl⟩, hev⟩
            refine ⟨u, ⟨hu, ?_⟩, rfl⟩
            have hmem : embed u =
                ⟨C.width + u.1, lt_of_lt_of_le (by have := u.2; omega) h2W⟩ := rfl
            rw [hmem, hcopy2 u] at hev; exact hev
          · rintro ⟨u, ⟨hu, hev⟩, rfl⟩
            have hmem : embed u =
                ⟨C.width + u.1, lt_of_lt_of_le (by have := u.2; omega) h2W⟩ := rfl
            exact ⟨⟨u, hu, rfl⟩, by rw [hmem, hcopy2 u]; exact hev⟩
        change decide (S₁.card < 2 * T₁.card) = decide (S₀.card < 2 * T₀.card)
        rw [hS₁_map, hT₁_map, Finset.card_map, Finset.card_map]
  have hfinal : ∀ w : Fin CN.width,
      CN.evalLayer x CN.depth w =
        if h : w.1 < C.outWidth then C.evalLayer x C.depth ⟨w.1, lt_of_lt_of_le h C.hout_le⟩
        else false := by
    intro w
    have hwN : w.1 < (n + 2) ^ (F.deg + 1) := hCNw ▸ w.2
    have he1 : 3 * F.depth + 3 < CN.depth := by rw [hCNd]; omega
    have he2 : 3 * F.depth + 4 < CN.depth := by rw [hCNd]; omega
    have he3 : 3 * F.depth + 5 < CN.depth := by rw [hCNd]; omega
    have hl1 : CN.evalLayer x (3 * F.depth + 4) w =
        if h : w.1 < C.outWidth then C.evalLayer x F.depth ⟨w.1, lt_of_lt_of_le h C.hout_le⟩
        else false := by
      conv_lhs => rw [LayeredCircuit.evalLayer]
      have hgl : CN.gateLayer ⟨3 * F.depth + 3, he1⟩ w = .or := by
        change (if (3 * F.depth + 3) % 3 = 0 then LayeredGateKind.or
          else if (3 * F.depth + 3) % 3 = 1 then .and else .maj) = .or
        simp [show (3 * F.depth + 3) % 3 = 0 by omega]
      simp only [he1, ↓reduceDIte, hgl]
      change decide (∃ a : Fin CN.width,
        normTCEdge F n ⟨3 * F.depth + 3, hCNd ▸ he1⟩ a ⟨w.1, hwN⟩ = true ∧
          CN.evalLayer x (3 * F.depth + 3) a = true) = _
      have hedge : ∀ a : Fin CN.width,
          normTCEdge F n ⟨3 * F.depth + 3, hCNd ▸ he1⟩ a ⟨w.1, hwN⟩ =
            decide (w.1 < C.outWidth ∧ a.1 = w.1) := by
        intro a; dsimp only [normTCEdge]
        have hne1 : 3 * F.depth + 3 ≠ 1 := by omega
        have hne2 : 3 * F.depth + 3 ≠ 2 := by omega
        simp [hne1, hne2, C]
      simp only [hedge]
      by_cases hw : w.1 < C.outWidth
      · simp only [hw, ↓reduceDIte, true_and]
        have hwa : w.1 < C.width := lt_of_lt_of_le hw C.hout_le
        rw [decide_exists_eq w.1 (CN.evalLayer x (3 * F.depth + 3)) w.2,
          hind F.depth le_rfl ⟨w.1, hwa⟩]
      · simp [hw]
    have hl2 : CN.evalLayer x (3 * F.depth + 5) w = CN.evalLayer x (3 * F.depth + 4) w := by
      conv_lhs => rw [LayeredCircuit.evalLayer]
      have hgl : CN.gateLayer ⟨3 * F.depth + 4, he2⟩ w = .and := by
        change (if (3 * F.depth + 4) % 3 = 0 then LayeredGateKind.or
          else if (3 * F.depth + 4) % 3 = 1 then .and else .maj) = .and
        simp [show (3 * F.depth + 4) % 3 = 1 by omega]
      simp only [he2, ↓reduceDIte, hgl]
      change decide (∀ a : Fin CN.width,
        normTCEdge F n ⟨3 * F.depth + 4, hCNd ▸ he2⟩ a ⟨w.1, hwN⟩ = true →
          CN.evalLayer x (3 * F.depth + 4) a = true) = _
      have hedge : ∀ a : Fin CN.width,
          normTCEdge F n ⟨3 * F.depth + 4, hCNd ▸ he2⟩ a ⟨w.1, hwN⟩ = decide (a.1 = w.1) := by
        intro a; dsimp only [normTCEdge]
        have hne1 : 3 * F.depth + 4 ≠ 1 := by omega
        have hne2 : 3 * F.depth + 4 ≠ 2 := by omega
        have hnlt : ¬(3 * F.depth + 4 < 3 * F.depth + 3) := by omega
        simp [hne1, hne2, hnlt]
      simp only [hedge]
      exact decide_forall_eq w.1 (CN.evalLayer x (3 * F.depth + 4)) w.2
    have he3' : 3 * F.depth + 5 < 3 * F.depth + 6 := by omega
    conv_lhs => rw [hCNd, LayeredCircuit.evalLayer]
    have hgl : CN.gateLayer ⟨3 * F.depth + 5, hCNd ▸ he3'⟩ w = .maj := by
      change (if (3 * F.depth + 5) % 3 = 0 then LayeredGateKind.or
        else if (3 * F.depth + 5) % 3 = 1 then .and else .maj) = .maj
      simp [show (3 * F.depth + 5) % 3 = 2 by omega]
    have hedge_unfold : ∀ a : Fin CN.width,
        CN.edge ⟨3 * F.depth + 5, hCNd ▸ he3'⟩ a w =
          normTCEdge F n ⟨3 * F.depth + 5, hCNd ▸ he3'⟩ a ⟨w.1, hwN⟩ := fun _ ↦ rfl
    simp only [he3, ↓reduceDIte, hgl, hedge_unfold]
    have hedge : ∀ a : Fin CN.width,
        normTCEdge F n ⟨3 * F.depth + 5, hCNd ▸ he3'⟩ a ⟨w.1, hwN⟩ = decide (a = w) := by
      intro a; dsimp only [normTCEdge]
      have hne1 : 3 * F.depth + 5 ≠ 1 := by omega
      have hne2 : 3 * F.depth + 5 ≠ 2 := by omega
      have hnlt : ¬(3 * F.depth + 5 < 3 * F.depth + 3) := by omega
      simp [hne1, hne2, hnlt, Fin.ext_iff]
    simp only [hedge]
    rw [decide_maj_single w (CN.evalLayer x (3 * F.depth + 5)), hl2, hl1, F.hdepth n]
  rw [← hcomp n v hv]
  dsimp only [LayeredCircuit.evalNat, LayeredCircuit.evalOutBit]
  have hout_le : C.outWidth ≤ CN.outWidth := by
    have : CN.outWidth = CN.width := rfl
    rw [this]; exact le_trans C.hout_le (by omega)
  rw [← Finset.sum_subset (Finset.range_mono hout_le)]
  · refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hto : t < (F.circ n).outWidth := Finset.mem_range.mp ht
    have htoC : t < C.outWidth := hto
    have htn : t < CN.outWidth := lt_of_lt_of_le hto hout_le
    have hcn := hfinal ⟨t, htn⟩
    simp only [htoC, ↓reduceDIte] at hcn
    simp only [htn, hto, ↓reduceDIte]
    change (if CN.evalLayer x CN.depth ⟨t, htn⟩ = true then 1 else 0) * 2 ^ t =
      (if C.evalLayer x C.depth ⟨t, lt_of_lt_of_le hto C.hout_le⟩ = true then 1 else 0) * 2 ^ t
    rw [hcn]
  · intro t ht hnot
    rw [Finset.mem_range] at ht hnot
    have hnotC : ¬(t < C.outWidth) := hnot
    have hcn := hfinal ⟨t, ht⟩
    simp only [hnotC, ↓reduceDIte] at hcn
    simp only [ht, ↓reduceDIte]
    have hcn' : CN.evalLayer (encodeArgs n v) CN.depth ⟨t, ht⟩ = false := hcn
    rw [hcn']; simp

/-- Every non-uniform `FAC⁰` function admits a strict normal-form `AC` circuit family `F'` in
`ACDL_{F'}` over `{C, L₀ⁱⁿ, L₀¬}` (Section 3.4.1, Proposition 28). -/
theorem inACDLWith_normal_of_inNonUniformFAC0 {p : ℕ} {f : (Fin p → ℕ) → ℕ}
    (hf : InNonUniformFAC0 f) :
    ∃ F : LayeredCircuitFam p,
      F.IsStrictACNormalForm ∧ F.Computes f ∧ InACDLWith (circNormalOfFamily F) f := by
  rcases hf with ⟨F, hAC, hcomp⟩
  refine ⟨normalizeACFam F, normalizeACFam_isStrictNormal F,
    normalizeACFam_computes hAC hcomp,
    inACDLWith_normal_of_computes (normalizeACFam_isStrictNormal F)
      (normalizeACFam_computes hAC hcomp)⟩

/-- Every non-uniform `FTC⁰` function admits a strict normal-form `TC` circuit family `F'` in
`TCDL_{F'}` over `{C, L₀ⁱⁿ, L₀¬}` (Section 3.4.2, Proposition 31). -/
theorem inTCDLWith_normal_of_inNonUniformFTC0 {p : ℕ} {f : (Fin p → ℕ) → ℕ}
    (hf : InNonUniformFTC0 f) :
    ∃ F : LayeredCircuitFam p,
      F.IsStrictTCNormalForm ∧ F.Computes f ∧ InTCDLWith (circNormalOfFamily F) f := by
  rcases hf with ⟨F, hcomp⟩
  refine ⟨normalizeTCFam F, normalizeTCFam_isStrictNormal F,
    normalizeTCFam_computes F hcomp,
    inTCDLWith_normal_of_computes (normalizeTCFam_isStrictNormal F)
      (normalizeTCFam_computes F hcomp)⟩

end Papers.lipics_mfcs_2024_10
