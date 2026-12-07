module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melissa Antonelli, Arnaud Durand, and
   Juha Kontinen, "A New Characterization of $\mathrm{FAC}^{0}$ via Discrete Ordinary
   Differential Equations", lipics-mfcs-2024-10, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2024.10. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import «Papers».lipics_mfcs_2024_10.DlogtimeFlatEval

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Top-Level Circuit Evaluation for `foToDlogFam` (`DlogtimeFlatEvalMain`)

Completes the correctness proof for `FOUniformSpec.foToDlogFam`:
- `evalLayer_stage0_top`: specializes `evalLayer_stage0_flat` to `q = 0, subId = 0` at `H`.
- Passthrough lemmas for stages `0, 1, 2, 3` (`evalLayer_stage0_pass`, `evalLayer_stage1`,
  `evalLayer_stage2`, `evalLayer_stage3`).
- `evalLayer_layer0_F`: layer `0` of `F` simulated at stages `4..9` (`ℓ = H + 2`).
- `evalLayer_step_F`: internal layers `0..depth - 1` of `F` simulated across sublayers `0..3`
  (including strict `.maj` simulation for `allowMaj = true`).
- `foToDlogFam_computes`: `(S.foToDlogFam allowMaj).Computes f` whenever `S.Matches F`,
  `F.Computes f`, and `allowMaj = true ∨ F.IsPureAC`.
-/

public section

namespace Papers.lipics_mfcs_2024_10

open Finset

/-! ### Top-Level Stage-0 Evaluation and Passthrough Lemmas -/

private theorem xsOfEnv_zero_eq (env : Fin 2 → ℕ) : xsOfEnv 0 env = fun _ ↦ 0 := by
  funext j
  dsimp [xsOfEnv]

theorem expWire_lt_width_of {p depth deg : ℕ} (S : FOUniformSpec p depth deg) (n : ℕ)
    {stage fId subId v0 v1 : ℕ}
    (hst : stage < 2 ^ (S.expFm * (binLen n + 2)))
    (hf : fId < 2 ^ (S.expFm * (binLen n + 2)))
    (hs : subId < 2 ^ (S.expFm * (binLen n + 2)))
    (h0 : v0 < 2 ^ (S.expFm * (binLen n + 2)))
    (h1 : v1 < 2 ^ (S.expFm * (binLen n + 2))) :
    expWire S n stage fId subId v0 v1 (fun _ ↦ 0) < (n + 2) ^ S.expDeg :=
  expWire_lt_width S n hst hf hs h0 h1 (fun _ ↦ Nat.two_pow_pos _)

private theorem evalLayer_stage0_top {p depth deg : ℕ} (allowMaj : Bool)
    (S : FOUniformSpec p depth deg) (n : ℕ) (x : Fin (p * n) → Bool)
    (fId : Fin (5 + 5 * depth)) {v0 v1 : ℕ}
    (hv0 : v0 < 2 ^ (S.expFm * (binLen n + 2)))
    (hv1 : v1 < 2 ^ (S.expFm * (binLen n + 2)))
    (hw : expWire S n 0 fId.1 0 v0 v1 (fun _ ↦ 0) < ((S.foToDlogFam allowMaj).circ n).width) :
    ((S.foToDlogFam allowMaj).circ n).evalLayer x S.maxFlatHeight
        ⟨expWire S n 0 fId.1 0 v0 v1 (fun _ ↦ 0), hw⟩ =
      if S.isEdgeNeg fId then !((S.rawFormula fId).eval n ![v0, v1])
      else (S.rawFormula fId).eval n ![v0, v1] := by
  let env : Fin 2 → ℕ := ![v0, v1]
  have henv : ∀ i : Fin 2, env i < 2 ^ (S.expFm * (binLen n + 2)) := fun i ↦ by
    fin_cases i <;> assumption
  have hev := evalLayer_stage0_flat allowMaj S n x fId S.maxFlatHeight le_rfl 0 0
    (S.dlogForm fId) (sliceMatches_self 0 (S.dlogForm fId))
    (by simpa using S.qDepth_le_maxFlatHeight fId) (S.qDepth_le_maxFlatHeight fId)
    env henv
  have hxs : xsOfEnv 0 env = fun _ ↦ 0 := xsOfEnv_zero_eq env
  have hv0' : env ⟨0, by omega⟩ = v0 := rfl
  have hv1' : env ⟨1, by omega⟩ = v1 := rfl
  have hw_eq : expWire S n 0 fId.1 0 (env ⟨0, by omega⟩) (env ⟨1, by omega⟩) (xsOfEnv 0 env) =
      expWire S n 0 fId.1 0 v0 v1 (fun _ ↦ 0) := by
    rw [hv0', hv1', hxs]
  rw [hw_eq] at hev
  exact (hev hw).trans (dlogForm_eval_expFm S fId n v0 v1)

private theorem evalLayer_passthrough_or {p depth deg : ℕ} (allowMaj : Bool)
    (S : FOUniformSpec p depth deg) (n ℓ : ℕ) (x : Fin (p * n) → Bool)
    (hℓ : ℓ < ((S.foToDlogFam allowMaj).circ n).depth)
    (w : Fin ((S.foToDlogFam allowMaj).circ n).width)
    (hgate : ((S.foToDlogFam allowMaj).circ n).gateLayer ⟨ℓ, hℓ⟩ w = .or)
    (hedge : ∀ a : Fin ((S.foToDlogFam allowMaj).circ n).width,
      ((S.foToDlogFam allowMaj).circ n).edge ⟨ℓ, hℓ⟩ a w = true ↔ a = w) :
    ((S.foToDlogFam allowMaj).circ n).evalLayer x (ℓ + 1) w =
      ((S.foToDlogFam allowMaj).circ n).evalLayer x ℓ w := by
  dsimp only [LayeredCircuit.evalLayer]
  simp only [hℓ, ↓reduceDIte, hgate]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨a, ha, hav⟩
    rwa [← (hedge a).mp ha]
  · intro hwv
    exact ⟨w, (hedge w).mpr rfl, hwv⟩

private theorem wire_eq_expWire_stage_zero_rest {p depth deg : ℕ}
    (S : FOUniformSpec p depth deg) (n a st k v0 : ℕ)
    (hk : k ≤ 1)
    (ha_pow : a < 2 ^ (S.slotCount * (S.expFm * (binLen n + 2))))
    (hst : binChunk a (S.expFm * (binLen n + 2)) S.slotStage = st)
    (hza : FOUniformSpec.zerosIco (S.expFm * (binLen n + 2)) k S.slotStage a = true)
    (ha0 : binChunk a (S.expFm * (binLen n + 2)) 0 = v0) :
    a = expWire S n st 0 0 v0 0 (fun _ ↦ 0) := by
  refine wire_eq_expWire_of_chunks S n a ha_pow hst ?_ ?_ ha0 ?_ (fun j hj ↦ ?_)
  · exact zerosIco_elim hza
      (by dsimp [FOUniformSpec.slotF, FOUniformSpec.slotStage]; omega)
      (by dsimp [FOUniformSpec.slotF, FOUniformSpec.slotStage]; omega)
  · exact zerosIco_elim hza
      (by dsimp [FOUniformSpec.slotSub, FOUniformSpec.slotStage]; omega)
      (by dsimp [FOUniformSpec.slotSub, FOUniformSpec.slotStage]; omega)
  · exact zerosIco_elim hza (by omega) (by dsimp [FOUniformSpec.slotStage]; omega)
  · exact zerosIco_elim hza (by omega)
      (by dsimp [FOUniformSpec.slotSub, FOUniformSpec.slotStage] at *; omega)

private theorem evalLayer_stage1 {p depth deg : ℕ} (allowMaj : Bool)
    (S : FOUniformSpec p depth deg) (n : ℕ) (x : Fin (p * n) → Bool)
    {pos : ℕ} (hpos : pos < 2 ^ (S.expFm * (binLen n + 2))) :
    ∀ ℓ ≤ S.maxFlatHeight,
      ∀ hw : expWire S n 1 0 0 pos 0 (fun _ ↦ 0) < ((S.foToDlogFam allowMaj).circ n).width,
        ((S.foToDlogFam allowMaj).circ n).evalLayer x ℓ
            ⟨expWire S n 1 0 0 pos 0 (fun _ ↦ 0), hw⟩ =
          if h : pos < p * n then x ⟨pos, h⟩ else false
  | 0, _, hw => by
      have hst : 1 < 2 ^ (S.expFm * (binLen n + 2)) :=
        S.const_lt_two_pow_chunkB n (by omega)
      have h0 : 0 < 2 ^ (S.expFm * (binLen n + 2)) := Nat.two_pow_pos _
      have hw_pow : expWire S n 1 0 0 pos 0 (fun _ ↦ 0) <
          2 ^ (S.slotCount * (S.expFm * (binLen n + 2))) :=
        expWire_lt_pow S n hst h0 h0 hpos h0 (fun _ ↦ h0)
      have hst1 := binChunk_expWire_stage S n hst h0 h0 hpos h0 (fun _ ↦ h0)
      have hc0 := binChunk_expWire_0 S n hst h0 h0 hpos h0 (fun _ ↦ h0)
      have hzs : FOUniformSpec.zerosIco (S.expFm * (binLen n + 2)) 1 S.slotStage
          (expWire S n 1 0 0 pos 0 (fun _ ↦ 0)) = true :=
        zerosIco_expWire S n hst h0 h0 hpos h0 (fun _ ↦ h0) le_rfl
          (fun _ _ ↦ by omega) (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
          (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      dsimp only [LayeredCircuit.evalLayer, FOUniformSpec.foToDlogFam, FOUniformSpec.expGate0]
      simp only [hw_pow, ↓reduceIte, hst1, hzs, hc0, show (1 : ℕ) ≠ 0 by omega]
      by_cases hpn : pos < p * n
      · simp only [hpn, ↓reduceIte, ↓reduceDIte]
      · simp only [hpn, ↓reduceIte, ↓reduceDIte]
  | ℓ + 1, hℓ, hw => by
      have hℓ_exp : ℓ < ((S.foToDlogFam allowMaj).circ n).depth := by
        dsimp [FOUniformSpec.foToDlogFam, FOUniformSpec.expDepth]; omega
      have ih := evalLayer_stage1 allowMaj S n x hpos ℓ (by omega) hw
      rw [← ih]
      have hst : 1 < 2 ^ (S.expFm * (binLen n + 2)) :=
        S.const_lt_two_pow_chunkB n (by omega)
      have h0 : 0 < 2 ^ (S.expFm * (binLen n + 2)) := Nat.two_pow_pos _
      have hw_pow : expWire S n 1 0 0 pos 0 (fun _ ↦ 0) <
          2 ^ (S.slotCount * (S.expFm * (binLen n + 2))) :=
        expWire_lt_pow S n hst h0 h0 hpos h0 (fun _ ↦ h0)
      have hst1 := binChunk_expWire_stage S n hst h0 h0 hpos h0 (fun _ ↦ h0)
      have hc0 := binChunk_expWire_0 S n hst h0 h0 hpos h0 (fun _ ↦ h0)
      have hzs : FOUniformSpec.zerosIco (S.expFm * (binLen n + 2)) 1 S.slotStage
          (expWire S n 1 0 0 pos 0 (fun _ ↦ 0)) = true :=
        zerosIco_expWire S n hst h0 h0 hpos h0 (fun _ ↦ h0) le_rfl
          (fun _ _ ↦ by omega) (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
          (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      have hgate : ((S.foToDlogFam allowMaj).circ n).gateLayer ⟨ℓ, hℓ_exp⟩
          ⟨expWire S n 1 0 0 pos 0 (fun _ ↦ 0), hw⟩ = .or := by
        dsimp only [FOUniformSpec.foToDlogFam, FOUniformSpec.expGateLayer]
        simp only [hw_pow, ↓reduceIte, show ℓ < S.maxFlatHeight by omega, hst1,
          show (1 : ℕ) ≠ 0 by omega]
      refine evalLayer_passthrough_or allowMaj S n ℓ x hℓ_exp _ hgate (fun a ↦ ?_)
      dsimp only [FOUniformSpec.foToDlogFam, FOUniformSpec.expEdge,
        FOUniformSpec.isPassthroughStage]
      simp only [hw_pow, and_true, show ℓ < S.maxFlatHeight by omega, hst1, hzs,
        show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, Bool.and_true]
      by_cases ha_pow : a.1 < 2 ^ (S.slotCount * (S.expFm * (binLen n + 2)))
      · simp only [ha_pow, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
          FOUniformSpec.eqRange_iff]
        constructor
        · rintro ⟨⟨hstA, hza⟩, heq⟩
          apply Fin.ext
          dsimp only
          exact wire_eq_expWire_stage_zero_rest S n a.1 1 1 pos (by omega) ha_pow hstA hza
            ((heq 0 (by omega)).trans hc0)
        · intro heqa
          subst heqa
          exact ⟨⟨hst1, hzs⟩, fun _ _ ↦ rfl⟩
      · simp only [ha_pow, ↓reduceIte, Bool.false_eq_true, false_iff]
        intro heq; subst heq; exact ha_pow hw_pow

private theorem evalLayer_stage2 {p depth deg : ℕ} (allowMaj : Bool)
    (S : FOUniformSpec p depth deg) (n : ℕ) (x : Fin (p * n) → Bool)
    {pos : ℕ} (hpos : pos < 2 ^ (S.expFm * (binLen n + 2))) :
    ∀ ℓ ≤ S.maxFlatHeight,
      ∀ hw : expWire S n 2 0 0 pos 0 (fun _ ↦ 0) < ((S.foToDlogFam allowMaj).circ n).width,
        ((S.foToDlogFam allowMaj).circ n).evalLayer x ℓ
            ⟨expWire S n 2 0 0 pos 0 (fun _ ↦ 0), hw⟩ =
          if h : pos < p * n then !x ⟨pos, h⟩ else false
  | 0, _, hw => by
      have hst : 2 < 2 ^ (S.expFm * (binLen n + 2)) :=
        S.const_lt_two_pow_chunkB n (by omega)
      have h0 : 0 < 2 ^ (S.expFm * (binLen n + 2)) := Nat.two_pow_pos _
      have hw_pow : expWire S n 2 0 0 pos 0 (fun _ ↦ 0) <
          2 ^ (S.slotCount * (S.expFm * (binLen n + 2))) :=
        expWire_lt_pow S n hst h0 h0 hpos h0 (fun _ ↦ h0)
      have hst2 := binChunk_expWire_stage S n hst h0 h0 hpos h0 (fun _ ↦ h0)
      have hc0 := binChunk_expWire_0 S n hst h0 h0 hpos h0 (fun _ ↦ h0)
      have hzs : FOUniformSpec.zerosIco (S.expFm * (binLen n + 2)) 1 S.slotStage
          (expWire S n 2 0 0 pos 0 (fun _ ↦ 0)) = true :=
        zerosIco_expWire S n hst h0 h0 hpos h0 (fun _ ↦ h0) le_rfl
          (fun _ _ ↦ by omega) (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
          (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      dsimp only [LayeredCircuit.evalLayer, FOUniformSpec.foToDlogFam, FOUniformSpec.expGate0]
      simp only [hw_pow, ↓reduceIte, hst2, hzs, hc0, show (2 : ℕ) ≠ 0 by omega,
        show (2 : ℕ) ≠ 1 by omega]
      by_cases hpn : pos < p * n
      · simp only [hpn, ↓reduceIte, ↓reduceDIte]
      · simp only [hpn, ↓reduceIte, ↓reduceDIte]
  | ℓ + 1, hℓ, hw => by
      have hℓ_exp : ℓ < ((S.foToDlogFam allowMaj).circ n).depth := by
        dsimp [FOUniformSpec.foToDlogFam, FOUniformSpec.expDepth]; omega
      have ih := evalLayer_stage2 allowMaj S n x hpos ℓ (by omega) hw
      rw [← ih]
      have hst : 2 < 2 ^ (S.expFm * (binLen n + 2)) :=
        S.const_lt_two_pow_chunkB n (by omega)
      have h0 : 0 < 2 ^ (S.expFm * (binLen n + 2)) := Nat.two_pow_pos _
      have hw_pow : expWire S n 2 0 0 pos 0 (fun _ ↦ 0) <
          2 ^ (S.slotCount * (S.expFm * (binLen n + 2))) :=
        expWire_lt_pow S n hst h0 h0 hpos h0 (fun _ ↦ h0)
      have hst2 := binChunk_expWire_stage S n hst h0 h0 hpos h0 (fun _ ↦ h0)
      have hc0 := binChunk_expWire_0 S n hst h0 h0 hpos h0 (fun _ ↦ h0)
      have hzs : FOUniformSpec.zerosIco (S.expFm * (binLen n + 2)) 1 S.slotStage
          (expWire S n 2 0 0 pos 0 (fun _ ↦ 0)) = true :=
        zerosIco_expWire S n hst h0 h0 hpos h0 (fun _ ↦ h0) le_rfl
          (fun _ _ ↦ by omega) (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
          (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      have hgate : ((S.foToDlogFam allowMaj).circ n).gateLayer ⟨ℓ, hℓ_exp⟩
          ⟨expWire S n 2 0 0 pos 0 (fun _ ↦ 0), hw⟩ = .or := by
        dsimp only [FOUniformSpec.foToDlogFam, FOUniformSpec.expGateLayer]
        simp only [hw_pow, ↓reduceIte, show ℓ < S.maxFlatHeight by omega, hst2,
          show (2 : ℕ) ≠ 0 by omega]
      refine evalLayer_passthrough_or allowMaj S n ℓ x hℓ_exp _ hgate (fun a ↦ ?_)
      dsimp only [FOUniformSpec.foToDlogFam, FOUniformSpec.expEdge,
        FOUniformSpec.isPassthroughStage]
      simp only [hw_pow, and_true, show ℓ < S.maxFlatHeight by omega, hst2, hzs,
        show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte, Bool.and_true]
      by_cases ha_pow : a.1 < 2 ^ (S.slotCount * (S.expFm * (binLen n + 2)))
      · simp only [ha_pow, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
          FOUniformSpec.eqRange_iff]
        constructor
        · rintro ⟨⟨hstA, hza⟩, heq⟩
          apply Fin.ext
          dsimp only
          exact wire_eq_expWire_stage_zero_rest S n a.1 2 1 pos (by omega) ha_pow hstA hza
            ((heq 0 (by omega)).trans hc0)
        · intro heqa
          subst heqa
          exact ⟨⟨hst2, hzs⟩, fun _ _ ↦ rfl⟩
      · simp only [ha_pow, ↓reduceIte, Bool.false_eq_true, false_iff]
        intro heq; subst heq; exact ha_pow hw_pow

private theorem expGateLayer_stage3_or {p depth deg : ℕ} (allowMaj : Bool)
    (S : FOUniformSpec p depth deg) (n ℓ b : ℕ)
    (hb_pow : b < 2 ^ (S.slotCount * (S.expFm * (binLen n + 2))))
    (hℓ : ℓ < S.maxFlatHeight + 2 + 4 * depth)
    (hst3 : binChunk b (S.expFm * (binLen n + 2)) S.slotStage = 3) :
    S.expGateLayer allowMaj n ℓ b = .or := by
  dsimp only [FOUniformSpec.expGateLayer]
  simp only [hb_pow, ↓reduceIte, hst3]
  by_cases h1 : ℓ < S.maxFlatHeight
  · simp [h1]
  · by_cases h2 : ℓ = S.maxFlatHeight
    · simp [h2]
    · by_cases h3 : ℓ = S.maxFlatHeight + 1
      · simp [h3]
      · simp only [h1, h2, h3, hℓ, ↓reduceIte]
        by_cases hs0 : (ℓ - (S.maxFlatHeight + 2)) % 4 = 0
        · simp [hs0]
        · by_cases hs1 : (ℓ - (S.maxFlatHeight + 2)) % 4 = 1
          · simp [hs1]
          · by_cases hs2 : (ℓ - (S.maxFlatHeight + 2)) % 4 = 2
            · simp [hs2]
            · simp [hs0, hs1, hs2]

private theorem expEdge_stage3_eq {p depth deg : ℕ} (allowMaj : Bool)
    (S : FOUniformSpec p depth deg) (n ℓ a b : ℕ)
    (hb_pow : b < 2 ^ (S.slotCount * (S.expFm * (binLen n + 2))))
    (hℓ : ℓ < S.maxFlatHeight + 2 + 4 * depth)
    (hst3 : binChunk b (S.expFm * (binLen n + 2)) S.slotStage = 3) :
    S.expEdge allowMaj n ℓ a b =
      if a < 2 ^ (S.slotCount * (S.expFm * (binLen n + 2))) then
        FOUniformSpec.isPassthroughStage (S.expFm * (binLen n + 2)) S.slotStage 3 0 a b
      else false := by
  dsimp only [FOUniformSpec.expEdge]
  by_cases ha_pow : a < 2 ^ (S.slotCount * (S.expFm * (binLen n + 2)))
  · simp only [ha_pow, hb_pow, and_self, ↓reduceIte, hst3]
    by_cases h1 : ℓ < S.maxFlatHeight
    · simp [h1]
    · by_cases h2 : ℓ = S.maxFlatHeight
      · simp [h2]
      · by_cases h3 : ℓ = S.maxFlatHeight + 1
        · simp [h3]
        · simp only [h1, h2, h3, hℓ, ↓reduceIte]
          by_cases hs0 : (ℓ - (S.maxFlatHeight + 2)) % 4 = 0
          · simp [hs0]
          · by_cases hs1 : (ℓ - (S.maxFlatHeight + 2)) % 4 = 1
            · simp [hs1]
            · by_cases hs2 : (ℓ - (S.maxFlatHeight + 2)) % 4 = 2
              · simp [hs2]
              · simp [hs0, hs1, hs2]
  · simp [ha_pow]

theorem evalLayer_stage3 {p depth deg : ℕ} (allowMaj : Bool)
    (S : FOUniformSpec p depth deg) (n : ℕ) (x : Fin (p * n) → Bool) :
    ∀ ℓ ≤ S.maxFlatHeight + 2 + 4 * depth,
      ∀ hw : expWire S n 3 0 0 0 0 (fun _ ↦ 0) < ((S.foToDlogFam allowMaj).circ n).width,
        ((S.foToDlogFam allowMaj).circ n).evalLayer x ℓ
            ⟨expWire S n 3 0 0 0 0 (fun _ ↦ 0), hw⟩ = true
  | 0, _, hw => by
      have hst : 3 < 2 ^ (S.expFm * (binLen n + 2)) :=
        S.const_lt_two_pow_chunkB n (by omega)
      have h0 : 0 < 2 ^ (S.expFm * (binLen n + 2)) := Nat.two_pow_pos _
      have hw_pow : expWire S n 3 0 0 0 0 (fun _ ↦ 0) <
          2 ^ (S.slotCount * (S.expFm * (binLen n + 2))) :=
        expWire_lt_pow S n hst h0 h0 h0 h0 (fun _ ↦ h0)
      have hst3 := binChunk_expWire_stage S n hst h0 h0 h0 h0 (fun _ ↦ h0)
      have hzs : FOUniformSpec.zerosIco (S.expFm * (binLen n + 2)) 0 S.slotStage
          (expWire S n 3 0 0 0 0 (fun _ ↦ 0)) = true :=
        zerosIco_expWire S n hst h0 h0 h0 h0 (fun _ ↦ h0) le_rfl
          (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
          (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      dsimp only [LayeredCircuit.evalLayer, FOUniformSpec.foToDlogFam, FOUniformSpec.expGate0]
      simp only [hw_pow, ↓reduceIte, hst3, hzs, show (3 : ℕ) ≠ 0 by omega,
        show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega]
  | ℓ + 1, hℓ, hw => by
      have hℓ_exp : ℓ < ((S.foToDlogFam allowMaj).circ n).depth := by
        dsimp [FOUniformSpec.foToDlogFam, FOUniformSpec.expDepth]; omega
      have ih := evalLayer_stage3 allowMaj S n x ℓ (by omega) hw
      rw [← ih]
      have hst : 3 < 2 ^ (S.expFm * (binLen n + 2)) :=
        S.const_lt_two_pow_chunkB n (by omega)
      have h0 : 0 < 2 ^ (S.expFm * (binLen n + 2)) := Nat.two_pow_pos _
      have hw_pow : expWire S n 3 0 0 0 0 (fun _ ↦ 0) <
          2 ^ (S.slotCount * (S.expFm * (binLen n + 2))) :=
        expWire_lt_pow S n hst h0 h0 h0 h0 (fun _ ↦ h0)
      have hst3 := binChunk_expWire_stage S n hst h0 h0 h0 h0 (fun _ ↦ h0)
      have hzs : FOUniformSpec.zerosIco (S.expFm * (binLen n + 2)) 0 S.slotStage
          (expWire S n 3 0 0 0 0 (fun _ ↦ 0)) = true :=
        zerosIco_expWire S n hst h0 h0 h0 h0 (fun _ ↦ h0) le_rfl
          (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
          (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      have hgate : ((S.foToDlogFam allowMaj).circ n).gateLayer ⟨ℓ, hℓ_exp⟩
          ⟨expWire S n 3 0 0 0 0 (fun _ ↦ 0), hw⟩ = .or :=
        expGateLayer_stage3_or allowMaj S n ℓ _ hw_pow (by omega) hst3
      refine evalLayer_passthrough_or allowMaj S n ℓ x hℓ_exp _ hgate (fun a ↦ ?_)
      dsimp only [FOUniformSpec.foToDlogFam]
      rw [expEdge_stage3_eq allowMaj S n ℓ a.1 _ hw_pow (by omega) hst3]
      by_cases ha_pow : a.1 < 2 ^ (S.slotCount * (S.expFm * (binLen n + 2)))
      · simp only [ha_pow, ↓reduceIte]
        dsimp only [FOUniformSpec.isPassthroughStage]
        simp only [hst3, hzs, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq,
          FOUniformSpec.eqRange_iff, and_true]
        constructor
        · rintro ⟨⟨hstA, hza⟩, _⟩
          apply Fin.ext
          dsimp only
          exact wire_eq_expWire_stage_zero_rest S n a.1 3 0 0 (by omega) ha_pow hstA hza
            (zerosIco_elim hza (by omega) (by dsimp [FOUniformSpec.slotStage]; omega))
        · intro heqa; subst heqa; exact ⟨⟨hst3, hzs⟩, fun _ _ ↦ rfl⟩
      · simp only [ha_pow, ↓reduceIte, Bool.false_eq_true, false_iff]
        intro heq; subst heq; exact ha_pow hw_pow

private theorem expGateLayer_stage0_pass_or {p depth deg : ℕ} (allowMaj : Bool)
    (S : FOUniformSpec p depth deg) (n ℓ b : ℕ)
    (hb_pow : b < 2 ^ (S.slotCount * (S.expFm * (binLen n + 2))))
    (h1 : S.maxFlatHeight ≤ ℓ) (h2 : ℓ < S.maxFlatHeight + 2 + 4 * depth)
    (hst0 : binChunk b (S.expFm * (binLen n + 2)) S.slotStage = 0) :
    S.expGateLayer allowMaj n ℓ b = .or := by
  dsimp only [FOUniformSpec.expGateLayer]
  simp only [hb_pow, ↓reduceIte, hst0, show ¬(ℓ < S.maxFlatHeight) by omega]
  by_cases hH : ℓ = S.maxFlatHeight
  · simp [hH]
  · by_cases hH1 : ℓ = S.maxFlatHeight + 1
    · simp [hH1]
    · simp only [hH, hH1, h2, ↓reduceIte]
      by_cases hs0 : (ℓ - (S.maxFlatHeight + 2)) % 4 = 0
      · simp [hs0]
      · by_cases hs1 : (ℓ - (S.maxFlatHeight + 2)) % 4 = 1
        · simp [hs1]
        · by_cases hs2 : (ℓ - (S.maxFlatHeight + 2)) % 4 = 2
          · simp [hs2]
          · simp [hs0, hs1, hs2]

private theorem expEdge_stage0_pass_eq {p depth deg : ℕ} (allowMaj : Bool)
    (S : FOUniformSpec p depth deg) (n ℓ a b : ℕ)
    (hb_pow : b < 2 ^ (S.slotCount * (S.expFm * (binLen n + 2))))
    (h1 : S.maxFlatHeight ≤ ℓ) (h2 : ℓ < S.maxFlatHeight + 2 + 4 * depth)
    (hst0 : binChunk b (S.expFm * (binLen n + 2)) S.slotStage = 0) :
    S.expEdge allowMaj n ℓ a b =
      if a < 2 ^ (S.slotCount * (S.expFm * (binLen n + 2))) then
        decide (binChunk a (S.expFm * (binLen n + 2)) S.slotStage = 0 ∧
          binChunk b (S.expFm * (binLen n + 2)) S.slotStage = 0 ∧
          binChunk a (S.expFm * (binLen n + 2)) S.slotF =
            binChunk b (S.expFm * (binLen n + 2)) S.slotF ∧
          binChunk b (S.expFm * (binLen n + 2)) S.slotF < 5 + 5 * depth ∧
          binChunk a (S.expFm * (binLen n + 2)) S.slotSub = 0 ∧
          binChunk b (S.expFm * (binLen n + 2)) S.slotSub = 0 ∧
          binChunk a (S.expFm * (binLen n + 2)) 0 = binChunk b (S.expFm * (binLen n + 2)) 0 ∧
          binChunk a (S.expFm * (binLen n + 2)) 1 = binChunk b (S.expFm * (binLen n + 2)) 1) &&
        FOUniformSpec.zerosIco (S.expFm * (binLen n + 2)) 2 S.slotSub a &&
        FOUniformSpec.zerosIco (S.expFm * (binLen n + 2)) 2 S.slotSub b
      else false := by
  dsimp only [FOUniformSpec.expEdge, FOUniformSpec.isPassthroughStage]
  by_cases ha_pow : a < 2 ^ (S.slotCount * (S.expFm * (binLen n + 2)))
  · simp only [ha_pow, hb_pow, and_self, ↓reduceIte, hst0, show ¬(ℓ < S.maxFlatHeight) by omega]
    by_cases hH : ℓ = S.maxFlatHeight
    · simp [hH]
    · by_cases hH1 : ℓ = S.maxFlatHeight + 1
      · simp [hH1]
      · simp only [hH, hH1, h2, ↓reduceIte]
        by_cases hs0 : (ℓ - (S.maxFlatHeight + 2)) % 4 = 0
        · simp [hs0]
        · by_cases hs1 : (ℓ - (S.maxFlatHeight + 2)) % 4 = 1
          · simp [hs1]
          · by_cases hs2 : (ℓ - (S.maxFlatHeight + 2)) % 4 = 2
            · simp [hs2]
            · simp [hs0, hs1, hs2]
  · simp [ha_pow]

theorem evalLayer_stage0_pass {p depth deg : ℕ} (allowMaj : Bool)
    (S : FOUniformSpec p depth deg) (n : ℕ) (x : Fin (p * n) → Bool)
    (fId : Fin (5 + 5 * depth)) {v0 v1 : ℕ}
    (hv0 : v0 < 2 ^ (S.expFm * (binLen n + 2)))
    (hv1 : v1 < 2 ^ (S.expFm * (binLen n + 2))) :
    ∀ k ≤ 2 + 4 * depth,
      ∀ hw : expWire S n 0 fId.1 0 v0 v1 (fun _ ↦ 0) < ((S.foToDlogFam allowMaj).circ n).width,
        ((S.foToDlogFam allowMaj).circ n).evalLayer x (S.maxFlatHeight + k)
            ⟨expWire S n 0 fId.1 0 v0 v1 (fun _ ↦ 0), hw⟩ =
          if S.isEdgeNeg fId then !((S.rawFormula fId).eval n ![v0, v1])
          else (S.rawFormula fId).eval n ![v0, v1]
  | 0, _, hw => by
      simpa using evalLayer_stage0_top allowMaj S n x fId hv0 hv1 hw
  | k + 1, hk, hw => by
      have ih := evalLayer_stage0_pass allowMaj S n x fId hv0 hv1 k (by omega) hw
      rw [← Nat.add_assoc, ← ih]
      set ℓ := S.maxFlatHeight + k
      have hℓ_exp : ℓ < ((S.foToDlogFam allowMaj).circ n).depth := by
        dsimp [FOUniformSpec.foToDlogFam, FOUniformSpec.expDepth, ℓ]; omega
      have h0 : 0 < 2 ^ (S.expFm * (binLen n + 2)) := Nat.two_pow_pos _
      have hf : fId.1 < 2 ^ (S.expFm * (binLen n + 2)) :=
        S.const_lt_two_pow_chunkB n (by omega)
      have hw_pow : expWire S n 0 fId.1 0 v0 v1 (fun _ ↦ 0) <
          2 ^ (S.slotCount * (S.expFm * (binLen n + 2))) :=
        expWire_lt_pow S n h0 hf h0 hv0 hv1 (fun _ ↦ h0)
      have hst0 := binChunk_expWire_stage S n h0 hf h0 hv0 hv1 (fun _ ↦ h0)
      have hf0 := binChunk_expWire_f S n h0 hf h0 hv0 hv1 (fun _ ↦ h0)
      have hs0 := binChunk_expWire_sub S n h0 hf h0 hv0 hv1 (fun _ ↦ h0)
      have hc0 := binChunk_expWire_0 S n h0 hf h0 hv0 hv1 (fun _ ↦ h0)
      have hc1 := binChunk_expWire_1 S n h0 hf h0 hv0 hv1 (fun _ ↦ h0)
      have hzs : FOUniformSpec.zerosIco (S.expFm * (binLen n + 2)) 2 S.slotSub
          (expWire S n 0 fId.1 0 v0 v1 (fun _ ↦ 0)) = true :=
        zerosIco_expWire S n h0 hf h0 hv0 hv1 (fun _ ↦ h0)
          (by dsimp [FOUniformSpec.slotStage, FOUniformSpec.slotSub]; omega)
          (fun _ _ ↦ by omega) (fun _ _ ↦ by omega) (fun _ _ _ _ ↦ rfl)
          (fun _ _ ↦ by omega)
          (fun _ _ ↦ by dsimp [FOUniformSpec.slotF, FOUniformSpec.slotSub] at *; omega)
      have hgate : ((S.foToDlogFam allowMaj).circ n).gateLayer ⟨ℓ, hℓ_exp⟩
          ⟨expWire S n 0 fId.1 0 v0 v1 (fun _ ↦ 0), hw⟩ = .or :=
        expGateLayer_stage0_pass_or allowMaj S n ℓ _ hw_pow (by dsimp [ℓ]; omega)
          (by dsimp [ℓ]; omega) hst0
      refine evalLayer_passthrough_or allowMaj S n ℓ x hℓ_exp _ hgate (fun a ↦ ?_)
      dsimp only [FOUniformSpec.foToDlogFam]
      rw [expEdge_stage0_pass_eq allowMaj S n ℓ a.1 _ hw_pow (by dsimp [ℓ]; omega)
        (by dsimp [ℓ]; omega) hst0]
      by_cases ha_pow : a.1 < 2 ^ (S.slotCount * (S.expFm * (binLen n + 2)))
      · simp only [ha_pow, ↓reduceIte, hst0, hf0, hs0, hc0, hc1, hzs, fId.2,
          true_and, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨⟨hstA, hfA, hsA, ha0, ha1⟩, hza⟩
          apply Fin.ext
          dsimp only
          exact wire_eq_expWire_of_chunks S n a.1 ha_pow hstA hfA hsA ha0 ha1 (fun j hj ↦
            zerosIco_elim hza (by omega) (by dsimp [FOUniformSpec.slotSub]; omega))
        · intro heqa; subst heqa
          exact ⟨⟨hst0, hf0, hs0, hc0, hc1⟩, hzs⟩
      · simp only [ha_pow, ↓reduceIte, Bool.false_eq_true, false_iff]
        intro heq; subst heq; exact ha_pow hw_pow

theorem evalLayer_layer0_F {p : ℕ} {F : LayeredCircuitFam p}
    (allowMaj : Bool) (S : FOUniformSpec p F.depth F.deg) (hM : S.Matches F)
    (n : ℕ) (x : Fin (p * n) → Bool) :
    ∀ v < 2 ^ (S.expFm * (binLen n + 2)),
      (∀ hw8 : expWire S n 8 0 0 v 0 (fun _ ↦ 0) < ((S.foToDlogFam allowMaj).circ n).width,
        ((S.foToDlogFam allowMaj).circ n).evalLayer x (S.maxFlatHeight + 2)
            ⟨expWire S n 8 0 0 v 0 (fun _ ↦ 0), hw8⟩ =
          if hv : v < (F.circ n).width then (F.circ n).evalLayer x 0 ⟨v, hv⟩ else false) ∧
      (∀ hw9 : expWire S n 9 0 0 v 0 (fun _ ↦ 0) < ((S.foToDlogFam allowMaj).circ n).width,
        ((S.foToDlogFam allowMaj).circ n).evalLayer x (S.maxFlatHeight + 2)
            ⟨expWire S n 9 0 0 v 0 (fun _ ↦ 0), hw9⟩ =
          if hv : v < (F.circ n).width then !((F.circ n).evalLayer x 0 ⟨v, hv⟩) else false) := by
  intro v hv
  have h0 : 0 < 2 ^ (S.expFm * (binLen n + 2)) := Nat.two_pow_pos _
  have h1 : 1 < 2 ^ (S.expFm * (binLen n + 2)) := S.const_lt_two_pow_chunkB n (by omega)
  have h2 : 2 < 2 ^ (S.expFm * (binLen n + 2)) := S.const_lt_two_pow_chunkB n (by omega)
  have h3 : 3 < 2 ^ (S.expFm * (binLen n + 2)) := S.const_lt_two_pow_chunkB n (by omega)
  have h4 : 4 < 2 ^ (S.expFm * (binLen n + 2)) := S.const_lt_two_pow_chunkB n (by omega)
  have h5 : 5 < 2 ^ (S.expFm * (binLen n + 2)) := S.const_lt_two_pow_chunkB n (by omega)
  have h6 : 6 < 2 ^ (S.expFm * (binLen n + 2)) := S.const_lt_two_pow_chunkB n (by omega)
  have h7 : 7 < 2 ^ (S.expFm * (binLen n + 2)) := S.const_lt_two_pow_chunkB n (by omega)
  have h8 : 8 < 2 ^ (S.expFm * (binLen n + 2)) := S.const_lt_two_pow_chunkB n (by omega)
  have h9 : 9 < 2 ^ (S.expFm * (binLen n + 2)) := S.const_lt_two_pow_chunkB n (by omega)
  have hH_exp : S.maxFlatHeight < ((S.foToDlogFam allowMaj).circ n).depth := by
    dsimp [FOUniformSpec.foToDlogFam, FOUniformSpec.expDepth]; omega
  have hH1_exp : S.maxFlatHeight + 1 < ((S.foToDlogFam allowMaj).circ n).depth := by
    dsimp [FOUniformSpec.foToDlogFam, FOUniformSpec.expDepth]; omega
  have hspec := rawFormula_eval_spec S hM n
  have hpn_lt : p * n < 2 ^ (S.expFm * (binLen n + 2)) := by
    have hle : FOUniformSpec.baseD0 p F.deg * (binLen n + 2) ≤ S.expFm * (binLen n + 2) := by
      have := S.two_baseD0_le_compKDeg
      have := S.compKDeg_mul_le_expFm
      exact Nat.mul_le_mul_right _ (by omega)
    exact lt_of_lt_of_le (FOUniformSpec.pn_lt_two_pow_baseD0 p F.deg n)
      (Nat.pow_le_pow_right (by decide) hle)
  have hzs_of : ∀ st (hst : st < 2 ^ (S.expFm * (binLen n + 2))) (pos : ℕ)
      (hpos : pos < 2 ^ (S.expFm * (binLen n + 2))),
      FOUniformSpec.zerosIco (S.expFm * (binLen n + 2)) 2 S.slotStage
        (expWire S n st 0 0 v pos (fun _ ↦ 0)) = true :=
    fun st hst pos hpos ↦ zerosIco_expWire S n hst h0 h0 hv hpos (fun _ ↦ h0) le_rfl
      (fun _ _ ↦ by omega) (fun _ _ ↦ by omega) (fun _ _ _ _ ↦ rfl)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  -- Helper for stages 4, 5, 6, 7 at layer `H + 1`
  have hst47 : ∀ st (hst : st < 2 ^ (S.expFm * (binLen n + 2))) (fI : Fin (5 + 5 * F.depth))
      (stX : ℕ) (hst_cases : st = 4 ∨ st = 5 ∨ st = 6 ∨ st = 7)
      (hfI : (fI.1 = 1 ∧ stX = 1 ∧ st = 4) ∨ (fI.1 = 2 ∧ stX = 2 ∧ st = 5) ∨
             (fI.1 = 1 ∧ stX = 2 ∧ st = 6) ∨ (fI.1 = 2 ∧ stX = 1 ∧ st = 7)),
      ∀ pos < 2 ^ (S.expFm * (binLen n + 2)),
      ∀ hw : expWire S n st 0 0 v pos (fun _ ↦ 0) < ((S.foToDlogFam allowMaj).circ n).width,
        ((S.foToDlogFam allowMaj).circ n).evalLayer x (S.maxFlatHeight + 1)
            ⟨expWire S n st 0 0 v pos (fun _ ↦ 0), hw⟩ =
          (((if S.isEdgeNeg fI then !((S.rawFormula fI).eval n ![v, pos])
             else (S.rawFormula fI).eval n ![v, pos])) &&
            if hpos : pos < p * n then (if stX = 1 then x ⟨pos, hpos⟩ else !x ⟨pos, hpos⟩)
            else false) := by
    intro st hst fI stX hst_cases hfI pos hpos hw
    have hw_pow : expWire S n st 0 0 v pos (fun _ ↦ 0) <
        2 ^ (S.slotCount * (S.expFm * (binLen n + 2))) :=
      expWire_lt_pow S n hst h0 h0 hv hpos (fun _ ↦ h0)
    have hst_ch := binChunk_expWire_stage S n hst h0 h0 hv hpos (fun _ ↦ h0)
    have hc0 := binChunk_expWire_0 S n hst h0 h0 hv hpos (fun _ ↦ h0)
    have hc1 := binChunk_expWire_1 S n hst h0 h0 hv hpos (fun _ ↦ h0)
    have hzs := hzs_of st hst pos hpos
    have hgate : ((S.foToDlogFam allowMaj).circ n).gateLayer ⟨S.maxFlatHeight, hH_exp⟩
        ⟨expWire S n st 0 0 v pos (fun _ ↦ 0), hw⟩ = .and := by
      dsimp only [FOUniformSpec.foToDlogFam, FOUniformSpec.expGateLayer]
      simp only [hw_pow, ↓reduceIte, lt_irrefl, hst_ch, hzs]
      rcases hst_cases with rfl | rfl | rfl | rfl <;> simp
    let wF := expWire S n 0 fI.1 0 v pos (fun _ ↦ 0)
    let wX := expWire S n stX 0 0 pos 0 (fun _ ↦ 0)
    have hfI_lt : fI.1 < 2 ^ (S.expFm * (binLen n + 2)) :=
      S.const_lt_two_pow_chunkB n (by omega)
    have hstX_lt : stX < 2 ^ (S.expFm * (binLen n + 2)) := S.const_lt_two_pow_chunkB n (by
      rcases hfI with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> omega)
    have hwF : wF < ((S.foToDlogFam allowMaj).circ n).width :=
      expWire_lt_width_of S n h0 hfI_lt h0 hv hpos
    have hwX : wX < ((S.foToDlogFam allowMaj).circ n).width :=
      expWire_lt_width_of S n hstX_lt h0 h0 hpos h0
    have hedge_iff : ∀ a : Fin ((S.foToDlogFam allowMaj).circ n).width,
        ((S.foToDlogFam allowMaj).circ n).edge ⟨S.maxFlatHeight, hH_exp⟩ a
          ⟨expWire S n st 0 0 v pos (fun _ ↦ 0), hw⟩ = true ↔ a.1 = wF ∨ a.1 = wX := by
      intro a
      dsimp only [FOUniformSpec.foToDlogFam, FOUniformSpec.expEdge,
        FOUniformSpec.isPassthroughStage]
      simp only [hw_pow, and_true, lt_irrefl, ↓reduceIte, hst_ch, hzs, hc0, hc1]
      by_cases ha_pow : a.1 < 2 ^ (S.slotCount * (S.expFm * (binLen n + 2)))
      · simp only [ha_pow, ↓reduceIte]
        have hf_nz : st ≠ 0 := by rcases hst_cases with rfl | rfl | rfl | rfl <;> omega
        have hf_ne3 : st ≠ 3 := by rcases hst_cases with rfl | rfl | rfl | rfl <;> omega
        simp only [hf_nz, hf_ne3, false_and, and_false, decide_false, Bool.false_and,
          Bool.false_or]
        have hF_iff : (decide (binChunk a.1 (S.expFm * (binLen n + 2)) S.slotStage = 0 ∧
              binChunk a.1 (S.expFm * (binLen n + 2)) S.slotF = fI.1 ∧
              binChunk a.1 (S.expFm * (binLen n + 2)) S.slotSub = 0 ∧
              binChunk a.1 (S.expFm * (binLen n + 2)) 0 = v ∧
              binChunk a.1 (S.expFm * (binLen n + 2)) 1 = pos) &&
              FOUniformSpec.zerosIco (S.expFm * (binLen n + 2)) 2 S.slotSub a.1) = true ↔
              a.1 = wF := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · rintro ⟨⟨hstA, hfA, hsA, ha0, ha1⟩, hza⟩
            exact wire_eq_expWire_of_chunks S n a.1 ha_pow hstA hfA hsA ha0 ha1 (fun j hj ↦
              zerosIco_elim hza (by omega) (by dsimp [FOUniformSpec.slotSub]; omega))
          · intro ha; rw [ha]
            exact ⟨⟨binChunk_expWire_stage S n h0 hfI_lt h0 hv hpos (fun _ ↦ h0),
              binChunk_expWire_f S n h0 hfI_lt h0 hv hpos (fun _ ↦ h0),
              binChunk_expWire_sub S n h0 hfI_lt h0 hv hpos (fun _ ↦ h0),
              binChunk_expWire_0 S n h0 hfI_lt h0 hv hpos (fun _ ↦ h0),
              binChunk_expWire_1 S n h0 hfI_lt h0 hv hpos (fun _ ↦ h0)⟩,
              zerosIco_expWire S n h0 hfI_lt h0 hv hpos (fun _ ↦ h0)
                (by dsimp [FOUniformSpec.slotStage, FOUniformSpec.slotSub]; omega)
                (fun _ _ ↦ by omega) (fun _ _ ↦ by omega) (fun _ _ _ _ ↦ rfl)
                (fun _ _ ↦ by omega)
                (fun _ _ ↦ by dsimp [FOUniformSpec.slotF, FOUniformSpec.slotSub] at *; omega)⟩
        have hX_iff : (decide (binChunk a.1 (S.expFm * (binLen n + 2)) S.slotStage = stX ∧
              binChunk a.1 (S.expFm * (binLen n + 2)) 0 = pos) &&
              FOUniformSpec.zerosIco (S.expFm * (binLen n + 2)) 1 S.slotStage a.1) = true ↔
              a.1 = wX := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · rintro ⟨⟨hstA, ha0⟩, hza⟩
            exact wire_eq_expWire_stage_zero_rest S n a.1 stX 1 pos (by omega) ha_pow hstA hza ha0
          · intro ha; rw [ha]
            exact ⟨⟨binChunk_expWire_stage S n hstX_lt h0 h0 hpos h0 (fun _ ↦ h0),
              binChunk_expWire_0 S n hstX_lt h0 h0 hpos h0 (fun _ ↦ h0)⟩,
              zerosIco_expWire S n hstX_lt h0 h0 hpos h0 (fun _ ↦ h0) le_rfl
                (fun _ _ ↦ by omega) (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
                (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)⟩
        rcases hfI with ⟨hf1, hx1, hs4⟩ | ⟨hf2, hx2, hs5⟩ | ⟨hf1, hx2, hs6⟩ | ⟨hf2, hx1, hs7⟩
        · rw [hf1] at hF_iff; rw [hx1] at hX_iff
          subst hs4; simp only [↓reduceIte, Bool.true_and, Bool.or_eq_true]
          exact or_congr hF_iff hX_iff
        · rw [hf2] at hF_iff; rw [hx2] at hX_iff
          subst hs5; simp only [show (5 : ℕ) ≠ 4 by omega, ↓reduceIte, Bool.true_and,
            Bool.or_eq_true]
          exact or_congr hF_iff hX_iff
        · rw [hf1] at hF_iff; rw [hx2] at hX_iff
          subst hs6; simp only [show (6 : ℕ) ≠ 4 by omega, show (6 : ℕ) ≠ 5 by omega,
            ↓reduceIte, Bool.true_and, Bool.or_eq_true]
          exact or_congr hF_iff hX_iff
        · rw [hf2] at hF_iff; rw [hx1] at hX_iff
          subst hs7; simp only [show (7 : ℕ) ≠ 4 by omega, show (7 : ℕ) ≠ 5 by omega,
            show (7 : ℕ) ≠ 6 by omega, ↓reduceIte, Bool.true_and, Bool.or_eq_true]
          exact or_congr hF_iff hX_iff
      · simp only [ha_pow, ↓reduceIte, Bool.false_eq_true, false_iff]
        rintro (ha | ha) <;>
          [exact ha_pow (ha ▸ expWire_lt_pow S n h0 hfI_lt h0 hv hpos (fun _ ↦ h0));
          exact ha_pow (ha ▸ expWire_lt_pow S n hstX_lt h0 h0 hpos h0 (fun _ ↦ h0))]
    have hevF := evalLayer_stage0_top allowMaj S n x fI hv hpos hwF
    have hevX : ((S.foToDlogFam allowMaj).circ n).evalLayer x S.maxFlatHeight ⟨wX, hwX⟩ =
        if hpos : pos < p * n then (if stX = 1 then x ⟨pos, hpos⟩ else !x ⟨pos, hpos⟩)
        else false := by
      rcases hfI with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
      · simpa [wX] using evalLayer_stage1 allowMaj S n x hpos S.maxFlatHeight le_rfl hwX
      · simpa [wX] using evalLayer_stage2 allowMaj S n x hpos S.maxFlatHeight le_rfl hwX
      · simpa [wX] using evalLayer_stage2 allowMaj S n x hpos S.maxFlatHeight le_rfl hwX
      · simpa [wX] using evalLayer_stage1 allowMaj S n x hpos S.maxFlatHeight le_rfl hwX
    dsimp only [LayeredCircuit.evalLayer]
    simp only [hH_exp, ↓reduceDIte, hgate]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, Bool.and_eq_true]
    constructor
    · intro hall
      refine ⟨?_, ?_⟩
      · rw [← hevF]; exact hall ⟨wF, hwF⟩ ((hedge_iff ⟨wF, hwF⟩).mpr (Or.inl rfl))
      · rw [← hevX]; exact hall ⟨wX, hwX⟩ ((hedge_iff ⟨wX, hwX⟩).mpr (Or.inr rfl))
    · rintro ⟨hFv, hVv⟩ a ha
      rcases (hedge_iff a).mp ha with ha_eq | ha_eq
      · have : a = ⟨wF, hwF⟩ := Fin.ext ha_eq
        rwa [this, hevF]
      · have : a = ⟨wX, hwX⟩ := Fin.ext ha_eq
        rwa [this, hevX]
  -- Now evaluate stage 8 and stage 9 at layer `H + 2`
  have hneg1 : S.isEdgeNeg ⟨1, by omega⟩ = false := rfl
  have hneg2 : S.isEdgeNeg ⟨2, by omega⟩ = false := rfl
  have hneg3 : S.isEdgeNeg ⟨3, by omega⟩ = false := rfl
  have hneg4 : S.isEdgeNeg ⟨4, by omega⟩ = false := rfl
  have hw_f3 : expWire S n 0 3 0 v 0 (fun _ ↦ 0) < ((S.foToDlogFam allowMaj).circ n).width :=
    expWire_lt_width_of S n h0 h3 h0 hv h0
  have hw_f4 : expWire S n 0 4 0 v 0 (fun _ ↦ 0) < ((S.foToDlogFam allowMaj).circ n).width :=
    expWire_lt_width_of S n h0 h4 h0 hv h0
  have hev_f3 : ((S.foToDlogFam allowMaj).circ n).evalLayer x (S.maxFlatHeight + 1)
      ⟨expWire S n 0 3 0 v 0 (fun _ ↦ 0), hw_f3⟩ =
      (S.rawFormula ⟨3, by omega⟩).eval n ![v, 0] := by
    have := evalLayer_stage0_pass allowMaj S n x ⟨3, by omega⟩ hv h0 1 (by omega) hw_f3
    simpa [hneg3] using this
  have hev_f4 : ((S.foToDlogFam allowMaj).circ n).evalLayer x (S.maxFlatHeight + 1)
      ⟨expWire S n 0 4 0 v 0 (fun _ ↦ 0), hw_f4⟩ =
      (S.rawFormula ⟨4, by omega⟩).eval n ![v, 0] := by
    have := evalLayer_stage0_pass allowMaj S n x ⟨4, by omega⟩ hv h0 1 (by omega) hw_f4
    simpa [hneg4] using this
  constructor
  · intro hw8
    have hw8_pow : expWire S n 8 0 0 v 0 (fun _ ↦ 0) <
        2 ^ (S.slotCount * (S.expFm * (binLen n + 2))) :=
      expWire_lt_pow S n h8 h0 h0 hv h0 (fun _ ↦ h0)
    have hst8 := binChunk_expWire_stage S n h8 h0 h0 hv h0 (fun _ ↦ h0)
    have hc0_8 := binChunk_expWire_0 S n h8 h0 h0 hv h0 (fun _ ↦ h0)
    have hzs8 : FOUniformSpec.zerosIco (S.expFm * (binLen n + 2)) 1 S.slotStage
        (expWire S n 8 0 0 v 0 (fun _ ↦ 0)) = true :=
      zerosIco_expWire S n h8 h0 h0 hv h0 (fun _ ↦ h0) le_rfl
        (fun _ _ ↦ by omega) (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    have hgate8 : ((S.foToDlogFam allowMaj).circ n).gateLayer ⟨S.maxFlatHeight + 1, hH1_exp⟩
        ⟨expWire S n 8 0 0 v 0 (fun _ ↦ 0), hw8⟩ = .or := by
      dsimp only [FOUniformSpec.foToDlogFam, FOUniformSpec.expGateLayer]
      simp only [hw8_pow, ↓reduceIte, show ¬(S.maxFlatHeight + 1 < S.maxFlatHeight) by omega,
        show S.maxFlatHeight + 1 ≠ S.maxFlatHeight by omega]
    rw [LayeredCircuit.evalLayer]
    simp only [hH1_exp, ↓reduceDIte, hgate8]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨a, ha, hav⟩
      dsimp only [FOUniformSpec.foToDlogFam, FOUniformSpec.expEdge,
        FOUniformSpec.isPassthroughStage] at ha
      simp only [hw8_pow, and_true, show ¬(S.maxFlatHeight + 1 < S.maxFlatHeight) by omega,
        show S.maxFlatHeight + 1 ≠ S.maxFlatHeight by omega, ↓reduceIte, hst8, hzs8, hc0_8,
        show (8 : ℕ) ≠ 0 by omega, show (8 : ℕ) ≠ 3 by omega, false_and, and_false, decide_false,
        Bool.false_and, Bool.false_or, Bool.true_and] at ha
      by_cases ha_pow : a.1 < 2 ^ (S.slotCount * (S.expFm * (binLen n + 2)))
      · simp only [ha_pow, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ha
        rcases ha with ⟨h45 | hf3, ha0⟩
        · rcases h45 with ⟨hstA | hstA, hza⟩
          · set pos := binChunk a.1 (S.expFm * (binLen n + 2)) 1
            have hpos_lt : pos < 2 ^ (S.expFm * (binLen n + 2)) := binChunk_lt_two_pow _ _ _
            have ha_eq : a.1 = expWire S n 4 0 0 v pos (fun _ ↦ 0) :=
              wire_eq_expWire_of_chunks S n a.1 ha_pow hstA
                (zerosIco_elim hza
                  (by dsimp [FOUniformSpec.slotF, FOUniformSpec.slotStage]; omega)
                  (by dsimp [FOUniformSpec.slotF, FOUniformSpec.slotStage]; omega))
                (zerosIco_elim hza
                  (by dsimp [FOUniformSpec.slotSub, FOUniformSpec.slotStage]; omega)
                  (by dsimp [FOUniformSpec.slotSub, FOUniformSpec.slotStage]; omega))
                ha0 rfl (fun j hj ↦ zerosIco_elim hza (by omega)
                  (by dsimp [FOUniformSpec.slotSub, FOUniformSpec.slotStage] at *; omega))
            have hw_a : expWire S n 4 0 0 v pos (fun _ ↦ 0) <
                ((S.foToDlogFam allowMaj).circ n).width :=
              expWire_lt_width_of S n h4 h0 h0 hv hpos_lt
            have ha_fin : a = ⟨expWire S n 4 0 0 v pos (fun _ ↦ 0), hw_a⟩ := Fin.ext ha_eq
            rw [ha_fin, hst47 4 h4 ⟨1, by omega⟩ 1 (Or.inl rfl) (Or.inl ⟨rfl, rfl, rfl⟩)
              pos hpos_lt hw_a] at hav
            simp only [hneg1, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hav
            rcases hav with ⟨hraw, hx⟩
            rw [hspec.2.1 v pos] at hraw
            simp only [decide_eq_true_eq] at hraw
            rcases hraw with ⟨hv0, hpos_pn, hg0⟩
            simp only [hv0, ↓reduceDIte, LayeredCircuit.evalLayer, hg0, hpos_pn]
            simpa [hpos_pn] using hx
          · set pos := binChunk a.1 (S.expFm * (binLen n + 2)) 1
            have hpos_lt : pos < 2 ^ (S.expFm * (binLen n + 2)) := binChunk_lt_two_pow _ _ _
            have ha_eq : a.1 = expWire S n 5 0 0 v pos (fun _ ↦ 0) :=
              wire_eq_expWire_of_chunks S n a.1 ha_pow hstA
                (zerosIco_elim hza
                  (by dsimp [FOUniformSpec.slotF, FOUniformSpec.slotStage]; omega)
                  (by dsimp [FOUniformSpec.slotF, FOUniformSpec.slotStage]; omega))
                (zerosIco_elim hza
                  (by dsimp [FOUniformSpec.slotSub, FOUniformSpec.slotStage]; omega)
                  (by dsimp [FOUniformSpec.slotSub, FOUniformSpec.slotStage]; omega))
                ha0 rfl (fun j hj ↦ zerosIco_elim hza (by omega)
                  (by dsimp [FOUniformSpec.slotSub, FOUniformSpec.slotStage] at *; omega))
            have hw_a : expWire S n 5 0 0 v pos (fun _ ↦ 0) <
                ((S.foToDlogFam allowMaj).circ n).width :=
              expWire_lt_width_of S n h5 h0 h0 hv hpos_lt
            have ha_fin : a = ⟨expWire S n 5 0 0 v pos (fun _ ↦ 0), hw_a⟩ := Fin.ext ha_eq
            rw [ha_fin, hst47 5 h5 ⟨2, by omega⟩ 2 (Or.inr (Or.inl rfl))
              (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) pos hpos_lt hw_a] at hav
            simp only [hneg2, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hav
            rcases hav with ⟨hraw, hx⟩
            rw [hspec.2.2.1 v pos] at hraw
            simp only [decide_eq_true_eq] at hraw
            rcases hraw with ⟨hv0, hpos_pn, hg0⟩
            simp only [hv0, ↓reduceDIte, LayeredCircuit.evalLayer, hg0, hpos_pn]
            simpa [hpos_pn] using hx
        · rcases hf3 with ⟨⟨hstA, hfA, hsA, ha1⟩, hza⟩
          have ha_eq : a.1 = expWire S n 0 3 0 v 0 (fun _ ↦ 0) :=
            wire_eq_expWire_of_chunks S n a.1 ha_pow hstA hfA hsA ha0 ha1 (fun j hj ↦
              zerosIco_elim hza (by omega) (by dsimp [FOUniformSpec.slotSub]; omega))
          have ha_fin : a = ⟨expWire S n 0 3 0 v 0 (fun _ ↦ 0), hw_f3⟩ := Fin.ext ha_eq
          rw [ha_fin, hev_f3, hspec.2.2.2.1 v 0] at hav
          simp only [decide_eq_true_eq] at hav
          rcases hav with ⟨hv0, _, hg0⟩
          simp only [hv0, ↓reduceDIte, LayeredCircuit.evalLayer, hg0]
      · simp only [ha_pow, ↓reduceIte, Bool.false_eq_true] at ha
    · intro hval
      split_ifs at hval with hv_lt
      have hg0 := ((F.circ n).hgate0 ⟨v, hv_lt⟩)
      rcases hg0 with ⟨pos, hpos_pn, hg0_in | hg0_not⟩ | ⟨val, hg0_const⟩
      · have hpos_lt : pos < 2 ^ (S.expFm * (binLen n + 2)) := lt_trans hpos_pn hpn_lt
        have hw4 : expWire S n 4 0 0 v pos (fun _ ↦ 0) <
            ((S.foToDlogFam allowMaj).circ n).width :=
          expWire_lt_width_of S n h4 h0 h0 hv hpos_lt
        refine ⟨⟨expWire S n 4 0 0 v pos (fun _ ↦ 0), hw4⟩, ?_, ?_⟩
        · dsimp only [FOUniformSpec.foToDlogFam, FOUniformSpec.expEdge]
          have hw4_pow := expWire_lt_pow S n h4 h0 h0 hv hpos_lt (fun _ ↦ h0)
          have hst4 := binChunk_expWire_stage S n h4 h0 h0 hv hpos_lt (fun _ ↦ h0)
          have h0_4 := binChunk_expWire_0 S n h4 h0 h0 hv hpos_lt (fun _ ↦ h0)
          have hzs4 := hzs_of 4 h4 pos hpos_lt
          simp [hw8_pow, hw4_pow, show ¬(S.maxFlatHeight + 1 < S.maxFlatHeight) by omega,
            hst8, hzs8, hc0_8, hst4, h0_4, hzs4]
        · rw [hst47 4 h4 ⟨1, by omega⟩ 1 (Or.inl rfl) (Or.inl ⟨rfl, rfl, rfl⟩) pos hpos_lt hw4]
          simp only [hneg1, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, hspec.2.1 v pos]
          simp only [decide_eq_true_eq, hpos_pn, ↓reduceDIte]
          refine ⟨⟨hv_lt, trivial, hg0_in⟩, ?_⟩
          dsimp [LayeredCircuit.evalLayer] at hval
          rw [hg0_in] at hval
          simpa [hpos_pn] using hval
      · have hpos_lt : pos < 2 ^ (S.expFm * (binLen n + 2)) := lt_trans hpos_pn hpn_lt
        have hw5 : expWire S n 5 0 0 v pos (fun _ ↦ 0) <
            ((S.foToDlogFam allowMaj).circ n).width :=
          expWire_lt_width_of S n h5 h0 h0 hv hpos_lt
        refine ⟨⟨expWire S n 5 0 0 v pos (fun _ ↦ 0), hw5⟩, ?_, ?_⟩
        · dsimp only [FOUniformSpec.foToDlogFam, FOUniformSpec.expEdge]
          have hw5_pow := expWire_lt_pow S n h5 h0 h0 hv hpos_lt (fun _ ↦ h0)
          have hst5 := binChunk_expWire_stage S n h5 h0 h0 hv hpos_lt (fun _ ↦ h0)
          have h0_5 := binChunk_expWire_0 S n h5 h0 h0 hv hpos_lt (fun _ ↦ h0)
          have hzs5 := hzs_of 5 h5 pos hpos_lt
          simp [hw8_pow, hw5_pow, show ¬(S.maxFlatHeight + 1 < S.maxFlatHeight) by omega,
            hst8, hzs8, hc0_8, hst5, h0_5, hzs5]
        · rw [hst47 5 h5 ⟨2, by omega⟩ 2 (Or.inr (Or.inl rfl)) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
              pos hpos_lt hw5]
          simp only [hneg2, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, hspec.2.2.1 v pos]
          simp only [decide_eq_true_eq, hpos_pn, ↓reduceDIte]
          refine ⟨⟨hv_lt, trivial, hg0_not⟩, ?_⟩
          dsimp [LayeredCircuit.evalLayer] at hval
          rw [hg0_not] at hval
          simpa [hpos_pn] using hval
      · cases val
        · dsimp [LayeredCircuit.evalLayer] at hval
          rw [hg0_const] at hval
          simp at hval
        · refine ⟨⟨expWire S n 0 3 0 v 0 (fun _ ↦ 0), hw_f3⟩, ?_, ?_⟩
          · dsimp only [FOUniformSpec.foToDlogFam, FOUniformSpec.expEdge]
            have hw3_pow := expWire_lt_pow S n h0 h3 h0 hv h0 (fun _ ↦ h0)
            have hst_3 := binChunk_expWire_stage S n h0 h3 h0 hv h0 (fun _ ↦ h0)
            have hf_3 := binChunk_expWire_f S n h0 h3 h0 hv h0 (fun _ ↦ h0)
            have hs_3 := binChunk_expWire_sub S n h0 h3 h0 hv h0 (fun _ ↦ h0)
            have h0_3 := binChunk_expWire_0 S n h0 h3 h0 hv h0 (fun _ ↦ h0)
            have h1_3 := binChunk_expWire_1 S n h0 h3 h0 hv h0 (fun _ ↦ h0)
            have hzs3 : FOUniformSpec.zerosIco (S.expFm * (binLen n + 2)) 2 S.slotSub
                (expWire S n 0 3 0 v 0 (fun _ ↦ 0)) = true :=
              zerosIco_expWire S n h0 h3 h0 hv h0 (fun _ ↦ h0)
                (by dsimp [FOUniformSpec.slotStage, FOUniformSpec.slotSub]; omega)
                (fun _ _ ↦ by omega) (fun _ _ ↦ by omega) (fun _ _ _ _ ↦ rfl)
                (fun _ _ ↦ by omega)
                (fun _ _ ↦ by dsimp [FOUniformSpec.slotF, FOUniformSpec.slotSub] at *; omega)
            simp [hw8_pow, hw3_pow, show ¬(S.maxFlatHeight + 1 < S.maxFlatHeight) by omega,
              hst8, hzs8, hc0_8, hst_3, hf_3, hs_3, h0_3, h1_3, hzs3]
          · rw [hev_f3, hspec.2.2.2.1 v 0]
            simp [hv_lt, hg0_const]
  · intro hw9
    have hw9_pow : expWire S n 9 0 0 v 0 (fun _ ↦ 0) <
        2 ^ (S.slotCount * (S.expFm * (binLen n + 2))) :=
      expWire_lt_pow S n h9 h0 h0 hv h0 (fun _ ↦ h0)
    have hst9 := binChunk_expWire_stage S n h9 h0 h0 hv h0 (fun _ ↦ h0)
    have hc0_9 := binChunk_expWire_0 S n h9 h0 h0 hv h0 (fun _ ↦ h0)
    have hzs9 : FOUniformSpec.zerosIco (S.expFm * (binLen n + 2)) 1 S.slotStage
        (expWire S n 9 0 0 v 0 (fun _ ↦ 0)) = true :=
      zerosIco_expWire S n h9 h0 h0 hv h0 (fun _ ↦ h0) le_rfl
        (fun _ _ ↦ by omega) (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    have hgate9 : ((S.foToDlogFam allowMaj).circ n).gateLayer ⟨S.maxFlatHeight + 1, hH1_exp⟩
        ⟨expWire S n 9 0 0 v 0 (fun _ ↦ 0), hw9⟩ = .or := by
      dsimp only [FOUniformSpec.foToDlogFam, FOUniformSpec.expGateLayer]
      simp only [hw9_pow, ↓reduceIte, show ¬(S.maxFlatHeight + 1 < S.maxFlatHeight) by omega,
        show S.maxFlatHeight + 1 ≠ S.maxFlatHeight by omega]
    rw [LayeredCircuit.evalLayer]
    simp only [hH1_exp, ↓reduceDIte, hgate9]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨a, ha, hav⟩
      dsimp only [FOUniformSpec.foToDlogFam, FOUniformSpec.expEdge,
        FOUniformSpec.isPassthroughStage] at ha
      simp only [hw9_pow, and_true, show ¬(S.maxFlatHeight + 1 < S.maxFlatHeight) by omega,
        show S.maxFlatHeight + 1 ≠ S.maxFlatHeight by omega, ↓reduceIte, hst9, hzs9, hc0_9,
        show (9 : ℕ) ≠ 0 by omega, show (9 : ℕ) ≠ 3 by omega, show (9 : ℕ) ≠ 8 by omega,
        false_and, and_false, decide_false, Bool.false_and, Bool.false_or, Bool.true_and] at ha
      by_cases ha_pow : a.1 < 2 ^ (S.slotCount * (S.expFm * (binLen n + 2)))
      · simp only [ha_pow, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ha
        rcases ha with ⟨h67 | hf4, ha0⟩
        · rcases h67 with ⟨hstA | hstA, hza⟩
          · set pos := binChunk a.1 (S.expFm * (binLen n + 2)) 1
            have hpos_lt : pos < 2 ^ (S.expFm * (binLen n + 2)) := binChunk_lt_two_pow _ _ _
            have ha_eq : a.1 = expWire S n 6 0 0 v pos (fun _ ↦ 0) :=
              wire_eq_expWire_of_chunks S n a.1 ha_pow hstA
                (zerosIco_elim hza
                  (by dsimp [FOUniformSpec.slotF, FOUniformSpec.slotStage]; omega)
                  (by dsimp [FOUniformSpec.slotF, FOUniformSpec.slotStage]; omega))
                (zerosIco_elim hza
                  (by dsimp [FOUniformSpec.slotSub, FOUniformSpec.slotStage]; omega)
                  (by dsimp [FOUniformSpec.slotSub, FOUniformSpec.slotStage]; omega))
                ha0 rfl (fun j hj ↦ zerosIco_elim hza (by omega)
                  (by dsimp [FOUniformSpec.slotSub, FOUniformSpec.slotStage] at *; omega))
            have hw_a : expWire S n 6 0 0 v pos (fun _ ↦ 0) <
                ((S.foToDlogFam allowMaj).circ n).width :=
              expWire_lt_width_of S n h6 h0 h0 hv hpos_lt
            have ha_fin : a = ⟨expWire S n 6 0 0 v pos (fun _ ↦ 0), hw_a⟩ := Fin.ext ha_eq
            rw [ha_fin, hst47 6 h6 ⟨1, by omega⟩ 2 (Or.inr (Or.inr (Or.inl rfl)))
              (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) pos hpos_lt hw_a] at hav
            simp only [hneg1, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hav
            rcases hav with ⟨hraw, hx⟩
            rw [hspec.2.1 v pos] at hraw
            simp only [decide_eq_true_eq] at hraw
            rcases hraw with ⟨hv0, hpos_pn, hg0⟩
            simp only [hv0, ↓reduceDIte, LayeredCircuit.evalLayer, hg0, hpos_pn]
            simpa [hpos_pn] using hx
          · set pos := binChunk a.1 (S.expFm * (binLen n + 2)) 1
            have hpos_lt : pos < 2 ^ (S.expFm * (binLen n + 2)) := binChunk_lt_two_pow _ _ _
            have ha_eq : a.1 = expWire S n 7 0 0 v pos (fun _ ↦ 0) :=
              wire_eq_expWire_of_chunks S n a.1 ha_pow hstA
                (zerosIco_elim hza
                  (by dsimp [FOUniformSpec.slotF, FOUniformSpec.slotStage]; omega)
                  (by dsimp [FOUniformSpec.slotF, FOUniformSpec.slotStage]; omega))
                (zerosIco_elim hza
                  (by dsimp [FOUniformSpec.slotSub, FOUniformSpec.slotStage]; omega)
                  (by dsimp [FOUniformSpec.slotSub, FOUniformSpec.slotStage]; omega))
                ha0 rfl (fun j hj ↦ zerosIco_elim hza (by omega)
                  (by dsimp [FOUniformSpec.slotSub, FOUniformSpec.slotStage] at *; omega))
            have hw_a : expWire S n 7 0 0 v pos (fun _ ↦ 0) <
                ((S.foToDlogFam allowMaj).circ n).width :=
              expWire_lt_width_of S n h7 h0 h0 hv hpos_lt
            have ha_fin : a = ⟨expWire S n 7 0 0 v pos (fun _ ↦ 0), hw_a⟩ := Fin.ext ha_eq
            rw [ha_fin, hst47 7 h7 ⟨2, by omega⟩ 1 (Or.inr (Or.inr (Or.inr rfl)))
              (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) pos hpos_lt hw_a] at hav
            simp only [hneg2, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hav
            rcases hav with ⟨hraw, hx⟩
            rw [hspec.2.2.1 v pos] at hraw
            simp only [decide_eq_true_eq] at hraw
            rcases hraw with ⟨hv0, hpos_pn, hg0⟩
            simp only [hv0, ↓reduceDIte, LayeredCircuit.evalLayer, hg0, hpos_pn]
            simpa [hpos_pn] using hx
        · rcases hf4 with ⟨⟨hstA, hfA, hsA, ha1⟩, hza⟩
          have ha_eq : a.1 = expWire S n 0 4 0 v 0 (fun _ ↦ 0) :=
            wire_eq_expWire_of_chunks S n a.1 ha_pow hstA hfA hsA ha0 ha1 (fun j hj ↦
              zerosIco_elim hza (by omega) (by dsimp [FOUniformSpec.slotSub]; omega))
          have ha_fin : a = ⟨expWire S n 0 4 0 v 0 (fun _ ↦ 0), hw_f4⟩ := Fin.ext ha_eq
          rw [ha_fin, hev_f4, hspec.2.2.2.2 v 0] at hav
          simp only [decide_eq_true_eq] at hav
          rcases hav with ⟨hv0, _, hg0⟩
          simp [hv0, LayeredCircuit.evalLayer, hg0]
      · simp only [ha_pow, ↓reduceIte, Bool.false_eq_true] at ha
    · intro hval
      split_ifs at hval with hv_lt
      have hg0 := ((F.circ n).hgate0 ⟨v, hv_lt⟩)
      rcases hg0 with ⟨pos, hpos_pn, hg0_in | hg0_not⟩ | ⟨val, hg0_const⟩
      · have hpos_lt : pos < 2 ^ (S.expFm * (binLen n + 2)) := lt_trans hpos_pn hpn_lt
        have hw6 : expWire S n 6 0 0 v pos (fun _ ↦ 0) <
            ((S.foToDlogFam allowMaj).circ n).width :=
          expWire_lt_width_of S n h6 h0 h0 hv hpos_lt
        refine ⟨⟨expWire S n 6 0 0 v pos (fun _ ↦ 0), hw6⟩, ?_, ?_⟩
        · dsimp only [FOUniformSpec.foToDlogFam, FOUniformSpec.expEdge]
          have hw6_pow := expWire_lt_pow S n h6 h0 h0 hv hpos_lt (fun _ ↦ h0)
          have hst6 := binChunk_expWire_stage S n h6 h0 h0 hv hpos_lt (fun _ ↦ h0)
          have h0_6 := binChunk_expWire_0 S n h6 h0 h0 hv hpos_lt (fun _ ↦ h0)
          have hzs6 := hzs_of 6 h6 pos hpos_lt
          simp [hw9_pow, hw6_pow, show ¬(S.maxFlatHeight + 1 < S.maxFlatHeight) by omega,
            hst9, hzs9, hc0_9, hst6, h0_6, hzs6, show (9 : ℕ) ≠ 8 by omega]
        · rw [hst47 6 h6 ⟨1, by omega⟩ 2 (Or.inr (Or.inr (Or.inl rfl)))
              (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) pos hpos_lt hw6]
          simp only [hneg1, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, hspec.2.1 v pos]
          simp only [decide_eq_true_eq, hpos_pn, ↓reduceDIte]
          refine ⟨⟨hv_lt, trivial, hg0_in⟩, ?_⟩
          dsimp [LayeredCircuit.evalLayer] at hval
          rw [hg0_in] at hval
          simpa [hpos_pn] using hval
      · have hpos_lt : pos < 2 ^ (S.expFm * (binLen n + 2)) := lt_trans hpos_pn hpn_lt
        have hw7 : expWire S n 7 0 0 v pos (fun _ ↦ 0) <
            ((S.foToDlogFam allowMaj).circ n).width :=
          expWire_lt_width_of S n h7 h0 h0 hv hpos_lt
        refine ⟨⟨expWire S n 7 0 0 v pos (fun _ ↦ 0), hw7⟩, ?_, ?_⟩
        · dsimp only [FOUniformSpec.foToDlogFam, FOUniformSpec.expEdge]
          have hw7_pow := expWire_lt_pow S n h7 h0 h0 hv hpos_lt (fun _ ↦ h0)
          have hst7 := binChunk_expWire_stage S n h7 h0 h0 hv hpos_lt (fun _ ↦ h0)
          have h0_7 := binChunk_expWire_0 S n h7 h0 h0 hv hpos_lt (fun _ ↦ h0)
          have hzs7 := hzs_of 7 h7 pos hpos_lt
          simp [hw9_pow, hw7_pow, show ¬(S.maxFlatHeight + 1 < S.maxFlatHeight) by omega,
            hst9, hzs9, hc0_9, hst7, h0_7, hzs7, show (9 : ℕ) ≠ 8 by omega]
        · rw [hst47 7 h7 ⟨2, by omega⟩ 1 (Or.inr (Or.inr (Or.inr rfl)))
              (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) pos hpos_lt hw7]
          simp only [hneg2, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, hspec.2.2.1 v pos]
          simp only [decide_eq_true_eq, hpos_pn, ↓reduceDIte]
          refine ⟨⟨hv_lt, trivial, hg0_not⟩, ?_⟩
          dsimp [LayeredCircuit.evalLayer] at hval
          rw [hg0_not] at hval
          simpa [hpos_pn] using hval
      · cases val
        · refine ⟨⟨expWire S n 0 4 0 v 0 (fun _ ↦ 0), hw_f4⟩, ?_, ?_⟩
          · dsimp only [FOUniformSpec.foToDlogFam, FOUniformSpec.expEdge]
            have hw4_pow := expWire_lt_pow S n h0 h4 h0 hv h0 (fun _ ↦ h0)
            have hst_4 := binChunk_expWire_stage S n h0 h4 h0 hv h0 (fun _ ↦ h0)
            have hf_4 := binChunk_expWire_f S n h0 h4 h0 hv h0 (fun _ ↦ h0)
            have hs_4 := binChunk_expWire_sub S n h0 h4 h0 hv h0 (fun _ ↦ h0)
            have h0_4 := binChunk_expWire_0 S n h0 h4 h0 hv h0 (fun _ ↦ h0)
            have h1_4 := binChunk_expWire_1 S n h0 h4 h0 hv h0 (fun _ ↦ h0)
            have hzs4 : FOUniformSpec.zerosIco (S.expFm * (binLen n + 2)) 2 S.slotSub
                (expWire S n 0 4 0 v 0 (fun _ ↦ 0)) = true :=
              zerosIco_expWire S n h0 h4 h0 hv h0 (fun _ ↦ h0)
                (by dsimp [FOUniformSpec.slotStage, FOUniformSpec.slotSub]; omega)
                (fun _ _ ↦ by omega) (fun _ _ ↦ by omega) (fun _ _ _ _ ↦ rfl)
                (fun _ _ ↦ by omega)
                (fun _ _ ↦ by dsimp [FOUniformSpec.slotF, FOUniformSpec.slotSub] at *; omega)
            simp [hw9_pow, hw4_pow, show ¬(S.maxFlatHeight + 1 < S.maxFlatHeight) by omega,
              hst9, hzs9, hc0_9, hst_4, hf_4, hs_4, h0_4, h1_4, hzs4, show (9 : ℕ) ≠ 8 by omega]
          · rw [hev_f4, hspec.2.2.2.2 v 0]
            simp [hv_lt, hg0_const]
        · dsimp [LayeredCircuit.evalLayer] at hval
          rw [hg0_const] at hval
          simp at hval

theorem width_lt_two_pow_chunkB {p : ℕ} {F : LayeredCircuitFam p}
    (S : FOUniformSpec p F.depth F.deg) (n : ℕ) :
    (F.circ n).width < 2 ^ (S.expFm * (binLen n + 2)) := by
  have hle : FOUniformSpec.baseD0 p F.deg * (binLen n + 2) ≤ S.expFm * (binLen n + 2) := by
    have := S.two_baseD0_le_compKDeg
    have := S.compKDeg_mul_le_expFm
    exact Nat.mul_le_mul_right _ (by omega)
  rw [F.hwidth n]
  exact lt_of_lt_of_le (FOUniformSpec.pow_deg_lt_two_pow_baseD0 p F.deg n)
    (Nat.pow_le_pow_right (by decide) hle)

private theorem isEdgeNeg_edgePos {p depth deg : ℕ} (S : FOUniformSpec p depth deg)
    (eF : Fin depth) :
    S.isEdgeNeg ⟨5 + 5 * eF.1 + 3, by omega⟩ = false := by
  dsimp only [FOUniformSpec.isEdgeNeg, Fin.val_mk]
  simp only [show ¬(5 + 5 * eF.1 + 3 < 5) by omega, ↓reduceDIte, decide_eq_false_iff_not]
  omega

private theorem isEdgeNeg_edgeNeg {p depth deg : ℕ} (S : FOUniformSpec p depth deg)
    (eF : Fin depth) :
    S.isEdgeNeg ⟨5 + 5 * eF.1 + 4, by omega⟩ = true := by
  dsimp only [FOUniformSpec.isEdgeNeg, Fin.val_mk]
  simp only [show ¬(5 + 5 * eF.1 + 4 < 5) by omega, ↓reduceDIte, decide_eq_true_eq]
  omega

theorem isEdgeNeg_gateLayer {p depth deg : ℕ} (S : FOUniformSpec p depth deg)
    (eF : Fin depth) (r : ℕ) (hr : r < 3) :
    S.isEdgeNeg ⟨5 + 5 * eF.1 + r, by omega⟩ = false := by
  change S.isEdgeNeg ⟨5 + 5 * eF.1 + r, by omega⟩ = false
  dsimp only [FOUniformSpec.isEdgeNeg, Fin.val_mk]
  simp only [show ¬(5 + 5 * eF.1 + r < 5) by omega, ↓reduceDIte, decide_eq_false_iff_not]
  omega

theorem evalLayer_step_10_13 {p : ℕ} {F : LayeredCircuitFam p}
    (allowMaj : Bool) (S : FOUniformSpec p F.depth F.deg) (hM : S.Matches F)
    (n : ℕ) (x : Fin (p * n) → Bool) (eF : Fin F.depth)
    (ih8 : ∀ u < 2 ^ (S.expFm * (binLen n + 2)),
      ∀ hw : expWire S n 8 0 0 u 0 (fun _ ↦ 0) < ((S.foToDlogFam allowMaj).circ n).width,
        ((S.foToDlogFam allowMaj).circ n).evalLayer x (S.maxFlatHeight + 2 + 4 * eF.1)
            ⟨expWire S n 8 0 0 u 0 (fun _ ↦ 0), hw⟩ =
          if hu : u < (F.circ n).width then (F.circ n).evalLayer x eF.1 ⟨u, hu⟩ else false)
    (ih9 : ∀ u < 2 ^ (S.expFm * (binLen n + 2)),
      ∀ hw : expWire S n 9 0 0 u 0 (fun _ ↦ 0) < ((S.foToDlogFam allowMaj).circ n).width,
        ((S.foToDlogFam allowMaj).circ n).evalLayer x (S.maxFlatHeight + 2 + 4 * eF.1)
            ⟨expWire S n 9 0 0 u 0 (fun _ ↦ 0), hw⟩ =
          if hu : u < (F.circ n).width then !((F.circ n).evalLayer x eF.1 ⟨u, hu⟩) else false)
    (u w : ℕ) (hu : u < 2 ^ (S.expFm * (binLen n + 2)))
    (hw_b : w < 2 ^ (S.expFm * (binLen n + 2))) :
    let ℓ1 := S.maxFlatHeight + 2 + 4 * eF.1 + 1
    let edgeUW : Bool := if h : u < (F.circ n).width ∧ w < (F.circ n).width then
      (F.circ n).edge ⟨eF.1, (F.hdepth n).symm ▸ eF.2⟩ ⟨u, h.1⟩ ⟨w, h.2⟩ else false
    let valU : Bool := if h : u < (F.circ n).width then
      (F.circ n).evalLayer x eF.1 ⟨u, h⟩ else false
    (∀ h10 : expWire S n 10 0 0 u w (fun _ ↦ 0) < ((S.foToDlogFam allowMaj).circ n).width,
      ((S.foToDlogFam allowMaj).circ n).evalLayer x ℓ1
          ⟨expWire S n 10 0 0 u w (fun _ ↦ 0), h10⟩ = (edgeUW && valU)) ∧
    (∀ h11 : expWire S n 11 0 0 u w (fun _ ↦ 0) < ((S.foToDlogFam allowMaj).circ n).width,
      ((S.foToDlogFam allowMaj).circ n).evalLayer x ℓ1
          ⟨expWire S n 11 0 0 u w (fun _ ↦ 0), h11⟩ = (!edgeUW || valU)) ∧
    (∀ h12 : expWire S n 12 0 0 u w (fun _ ↦ 0) < ((S.foToDlogFam allowMaj).circ n).width,
      ((S.foToDlogFam allowMaj).circ n).evalLayer x ℓ1
          ⟨expWire S n 12 0 0 u w (fun _ ↦ 0), h12⟩ = (edgeUW && !valU)) ∧
    (∀ h13 : expWire S n 13 0 0 u w (fun _ ↦ 0) < ((S.foToDlogFam allowMaj).circ n).width,
      ((S.foToDlogFam allowMaj).circ n).evalLayer x ℓ1
          ⟨expWire S n 13 0 0 u w (fun _ ↦ 0), h13⟩ = (!edgeUW || !valU)) := by
  set ℓ0 := S.maxFlatHeight + 2 + 4 * eF.1
  have hℓ0_exp : ℓ0 < ((S.foToDlogFam allowMaj).circ n).depth := by
    dsimp [FOUniformSpec.foToDlogFam, FOUniformSpec.expDepth, ℓ0]; omega
  have hℓ0_not_lt : ¬(ℓ0 < S.maxFlatHeight) := by dsimp [ℓ0]; omega
  have hℓ0_ne_H : ℓ0 ≠ S.maxFlatHeight := by dsimp [ℓ0]; omega
  have hℓ0_ne_H1 : ℓ0 ≠ S.maxFlatHeight + 1 := by dsimp [ℓ0]; omega
  have hℓ0_lt_tot : ℓ0 < S.maxFlatHeight + 2 + 4 * F.depth := by dsimp [ℓ0]; omega
  have heF_div : (ℓ0 - (S.maxFlatHeight + 2)) / 4 = eF.1 := by dsimp [ℓ0]; omega
  have hstep0 : (ℓ0 - (S.maxFlatHeight + 2)) % 4 = 0 := by dsimp [ℓ0]; omega
  have h0 : 0 < 2 ^ (S.expFm * (binLen n + 2)) := Nat.two_pow_pos _
  have hraw := rawFormula_eval_layer S hM n eF
  have hedge_eval : ∀ st (hst : st < 2 ^ (S.expFm * (binLen n + 2))) (isNeg : Bool) (stVal : ℕ)
      (hcases : (st = 10 ∧ isNeg = false ∧ stVal = 8) ∨
                (st = 11 ∧ isNeg = true ∧ stVal = 8) ∨
                (st = 12 ∧ isNeg = false ∧ stVal = 9) ∨
                (st = 13 ∧ isNeg = true ∧ stVal = 9)),
      ∀ hw : expWire S n st 0 0 u w (fun _ ↦ 0) < ((S.foToDlogFam allowMaj).circ n).width,
        ((S.foToDlogFam allowMaj).circ n).evalLayer x (ℓ0 + 1)
            ⟨expWire S n st 0 0 u w (fun _ ↦ 0), hw⟩ =
          let edgeUW : Bool := if h : u < (F.circ n).width ∧ w < (F.circ n).width then
            (F.circ n).edge ⟨eF.1, (F.hdepth n).symm ▸ eF.2⟩ ⟨u, h.1⟩ ⟨w, h.2⟩ else false
          let valU : Bool := if h : u < (F.circ n).width then
            (F.circ n).evalLayer x eF.1 ⟨u, h⟩ else false
          let eB := if isNeg then !edgeUW else edgeUW
          let vB := if stVal = 8 then valU else !valU
          if isNeg then (eB || vB) else (eB && vB) := by
    intro st hst isNeg stVal hcases hw
    have hw_pow : expWire S n st 0 0 u w (fun _ ↦ 0) <
        2 ^ (S.slotCount * (S.expFm * (binLen n + 2))) :=
      expWire_lt_pow S n hst h0 h0 hu hw_b (fun _ ↦ h0)
    have hst_ch := binChunk_expWire_stage S n hst h0 h0 hu hw_b (fun _ ↦ h0)
    have hc0 := binChunk_expWire_0 S n hst h0 h0 hu hw_b (fun _ ↦ h0)
    have hc1 := binChunk_expWire_1 S n hst h0 h0 hu hw_b (fun _ ↦ h0)
    have hzs : FOUniformSpec.zerosIco (S.expFm * (binLen n + 2)) 2 S.slotStage
        (expWire S n st 0 0 u w (fun _ ↦ 0)) = true :=
      zerosIco_expWire S n hst h0 h0 hu hw_b (fun _ ↦ h0) le_rfl
        (fun _ _ ↦ by omega) (fun _ _ ↦ by omega) (fun _ _ _ _ ↦ rfl)
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    let fIdVal := 5 + 5 * eF.1 + if isNeg then 4 else 3
    have hfId_lt : fIdVal < 5 + 5 * F.depth := by cases isNeg <;> dsimp [fIdVal] <;> omega
    have hfId_B : fIdVal < 2 ^ (S.expFm * (binLen n + 2)) :=
      S.const_lt_two_pow_chunkB n (by omega)
    have hstVal_B : stVal < 2 ^ (S.expFm * (binLen n + 2)) := S.const_lt_two_pow_chunkB n (by
      rcases hcases with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> omega)
    let wF := expWire S n 0 fIdVal 0 u w (fun _ ↦ 0)
    let wV := expWire S n stVal 0 0 u 0 (fun _ ↦ 0)
    have hwF := expWire_lt_width_of S n h0 hfId_B h0 hu hw_b
    have hwV := expWire_lt_width_of S n hstVal_B h0 h0 hu h0
    have hgate : ((S.foToDlogFam allowMaj).circ n).gateLayer ⟨ℓ0, hℓ0_exp⟩
        ⟨expWire S n st 0 0 u w (fun _ ↦ 0), hw⟩ = if isNeg then .or else .and := by
      dsimp only [FOUniformSpec.foToDlogFam, FOUniformSpec.expGateLayer]
      simp only [hw_pow, ↓reduceIte, hℓ0_not_lt, hℓ0_ne_H, hℓ0_ne_H1, hℓ0_lt_tot, hstep0,
        hst_ch, hzs]
      rcases hcases with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> simp
    have hedge_iff : ∀ a : Fin ((S.foToDlogFam allowMaj).circ n).width,
        ((S.foToDlogFam allowMaj).circ n).edge ⟨ℓ0, hℓ0_exp⟩ a
          ⟨expWire S n st 0 0 u w (fun _ ↦ 0), hw⟩ = true ↔ a.1 = wF ∨ a.1 = wV := by
      intro a
      dsimp only [FOUniformSpec.foToDlogFam, FOUniformSpec.expEdge,
        FOUniformSpec.isPassthroughStage]
      simp only [hw_pow, and_true, hℓ0_not_lt, hℓ0_ne_H, hℓ0_ne_H1, hℓ0_lt_tot, ↓reduceIte,
        heF_div, hstep0, hst_ch, hzs, hc0, hc1]
      by_cases ha_pow : a.1 < 2 ^ (S.slotCount * (S.expFm * (binLen n + 2)))
      · simp only [ha_pow, ↓reduceIte]
        have hst_ne0 : st ≠ 0 := by
          rcases hcases with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
        have hst_ne3 : st ≠ 3 := by
          rcases hcases with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
        simp only [hst_ne0, hst_ne3, false_and, and_false, decide_false, Bool.false_and,
          Bool.false_or]
        have hF_iff : (decide (binChunk a.1 (S.expFm * (binLen n + 2)) S.slotStage = 0 ∧
              binChunk a.1 (S.expFm * (binLen n + 2)) S.slotF = fIdVal ∧
              binChunk a.1 (S.expFm * (binLen n + 2)) S.slotSub = 0 ∧
              binChunk a.1 (S.expFm * (binLen n + 2)) 0 = u ∧
              binChunk a.1 (S.expFm * (binLen n + 2)) 1 = w) &&
              FOUniformSpec.zerosIco (S.expFm * (binLen n + 2)) 2 S.slotSub a.1) = true ↔
              a.1 = wF := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · rintro ⟨⟨hstA, hfA, hsA, ha0, ha1⟩, hza⟩
            exact wire_eq_expWire_of_chunks S n a.1 ha_pow hstA hfA hsA ha0 ha1 (fun j hj ↦
              zerosIco_elim hza (by omega) (by dsimp [FOUniformSpec.slotSub]; omega))
          · intro ha; rw [ha]
            exact ⟨⟨binChunk_expWire_stage S n h0 hfId_B h0 hu hw_b (fun _ ↦ h0),
              binChunk_expWire_f S n h0 hfId_B h0 hu hw_b (fun _ ↦ h0),
              binChunk_expWire_sub S n h0 hfId_B h0 hu hw_b (fun _ ↦ h0),
              binChunk_expWire_0 S n h0 hfId_B h0 hu hw_b (fun _ ↦ h0),
              binChunk_expWire_1 S n h0 hfId_B h0 hu hw_b (fun _ ↦ h0)⟩,
              zerosIco_expWire S n h0 hfId_B h0 hu hw_b (fun _ ↦ h0)
                (by dsimp [FOUniformSpec.slotStage, FOUniformSpec.slotSub]; omega)
                (fun _ _ ↦ by omega) (fun _ _ ↦ by omega) (fun _ _ _ _ ↦ rfl)
                (fun _ _ ↦ by omega)
                (fun _ _ ↦ by dsimp [FOUniformSpec.slotF, FOUniformSpec.slotSub] at *; omega)⟩
        have hV_iff : (decide (binChunk a.1 (S.expFm * (binLen n + 2)) S.slotStage = stVal ∧
              binChunk a.1 (S.expFm * (binLen n + 2)) 0 = u) &&
              FOUniformSpec.zerosIco (S.expFm * (binLen n + 2)) 1 S.slotStage a.1) = true ↔
              a.1 = wV := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · rintro ⟨⟨hstA, ha0⟩, hza⟩
            exact wire_eq_expWire_stage_zero_rest S n a.1 stVal 1 u (by omega) ha_pow hstA hza ha0
          · intro ha; rw [ha]
            exact ⟨⟨binChunk_expWire_stage S n hstVal_B h0 h0 hu h0 (fun _ ↦ h0),
              binChunk_expWire_0 S n hstVal_B h0 h0 hu h0 (fun _ ↦ h0)⟩,
              zerosIco_expWire S n hstVal_B h0 h0 hu h0 (fun _ ↦ h0) le_rfl
                (fun _ _ ↦ by omega) (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
                (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)⟩
        rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · simpa [fIdVal] using or_congr hF_iff hV_iff
        · simpa [fIdVal] using or_congr hF_iff hV_iff
        · simpa [fIdVal] using or_congr hF_iff hV_iff
        · simpa [fIdVal] using or_congr hF_iff hV_iff
      · simp only [ha_pow, ↓reduceIte, Bool.false_eq_true, false_iff]
        rintro (ha | ha) <;>
          [exact ha_pow (ha ▸ expWire_lt_pow S n h0 hfId_B h0 hu hw_b (fun _ ↦ h0));
          exact ha_pow (ha ▸ expWire_lt_pow S n hstVal_B h0 h0 hu h0 (fun _ ↦ h0))]
    have hevF : ((S.foToDlogFam allowMaj).circ n).evalLayer x ℓ0 ⟨wF, hwF⟩ =
        if isNeg then
          !(if h : u < (F.circ n).width ∧ w < (F.circ n).width then
              (F.circ n).edge ⟨eF.1, (F.hdepth n).symm ▸ eF.2⟩ ⟨u, h.1⟩ ⟨w, h.2⟩ else false)
        else
          if h : u < (F.circ n).width ∧ w < (F.circ n).width then
            (F.circ n).edge ⟨eF.1, (F.hdepth n).symm ▸ eF.2⟩ ⟨u, h.1⟩ ⟨w, h.2⟩ else false := by
      have hp := evalLayer_stage0_pass allowMaj S n x ⟨fIdVal, hfId_lt⟩ hu hw_b
        (2 + 4 * eF.1) (by omega) hwF
      rw [← Nat.add_assoc] at hp
      have hp' : ((S.foToDlogFam allowMaj).circ n).evalLayer x ℓ0 ⟨wF, hwF⟩ =
          if S.isEdgeNeg ⟨fIdVal, hfId_lt⟩ then
            !((S.rawFormula ⟨fIdVal, hfId_lt⟩).eval n ![u, w])
          else (S.rawFormula ⟨fIdVal, hfId_lt⟩).eval n ![u, w] := hp
      rw [hp']
      cases isNeg
      · have hneg : S.isEdgeNeg ⟨fIdVal, hfId_lt⟩ = false := by
          simpa [fIdVal] using isEdgeNeg_edgePos S eF
        have hrf : (S.rawFormula ⟨fIdVal, hfId_lt⟩).eval n ![u, w] =
            (decide (∃ (hv0 : u < (F.circ n).width) (hv1 : w < (F.circ n).width),
              (F.circ n).edge ⟨eF.1, (F.hdepth n).symm ▸ eF.2⟩ ⟨u, hv0⟩ ⟨w, hv1⟩ = true)) := by
          simpa [fIdVal] using hraw.2.2.2.1 u w
        simp only [hneg, Bool.false_eq_true, ↓reduceIte, hrf]
        by_cases hu : u < (F.circ n).width <;> by_cases hw : w < (F.circ n).width <;>
          simp [hu, hw]
      · have hneg : S.isEdgeNeg ⟨fIdVal, hfId_lt⟩ = true := by
          simpa [fIdVal] using isEdgeNeg_edgeNeg S eF
        have hrf : (S.rawFormula ⟨fIdVal, hfId_lt⟩).eval n ![u, w] =
            (decide (∃ (hv0 : u < (F.circ n).width) (hv1 : w < (F.circ n).width),
              (F.circ n).edge ⟨eF.1, (F.hdepth n).symm ▸ eF.2⟩ ⟨u, hv0⟩ ⟨w, hv1⟩ = true)) := by
          simpa [fIdVal] using hraw.2.2.2.2 u w
        simp only [hneg, ↓reduceIte, hrf]
        by_cases hu : u < (F.circ n).width <;> by_cases hw : w < (F.circ n).width <;>
          simp [hu, hw]
    have hevV : ((S.foToDlogFam allowMaj).circ n).evalLayer x ℓ0 ⟨wV, hwV⟩ =
        if stVal = 8 then
          if h : u < (F.circ n).width then (F.circ n).evalLayer x eF.1 ⟨u, h⟩ else false
        else
          if h : u < (F.circ n).width then !((F.circ n).evalLayer x eF.1 ⟨u, h⟩) else false := by
      rcases hcases with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      · simpa [ℓ0] using ih8 u hu hwV
      · simpa [ℓ0] using ih8 u hu hwV
      · simpa [ℓ0] using ih9 u hu hwV
      · simpa [ℓ0] using ih9 u hu hwV
    cases isNeg <;>
      dsimp only [LayeredCircuit.evalLayer] <;>
      simp only [hℓ0_exp, ↓reduceDIte, hgate, Bool.false_eq_true, ↓reduceIte]
    · simp only [Bool.false_eq_true, ↓reduceIte] at hevF
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, Bool.and_eq_true]
      constructor
      · intro hall
        refine ⟨?_, ?_⟩
        · rw [← hevF]; exact hall ⟨wF, hwF⟩ ((hedge_iff ⟨wF, hwF⟩).mpr (Or.inl rfl))
        · have hVv := hall ⟨wV, hwV⟩ ((hedge_iff ⟨wV, hwV⟩).mpr (Or.inr rfl))
          rw [hevV] at hVv
          rcases hcases with ⟨_, _, rfl⟩ | ⟨_, hneg, _⟩ | ⟨_, _, rfl⟩ | ⟨_, hneg, _⟩
          · exact hVv
          · cases hneg
          · by_cases hu_lt : u < (F.circ n).width
            · simpa [hu_lt] using hVv
            · simp [hu_lt] at hVv
          · cases hneg
      · rintro ⟨hFv, hVv⟩ a ha
        rcases (hedge_iff a).mp ha with ha_eq | ha_eq
        · have : a = ⟨wF, hwF⟩ := Fin.ext ha_eq
          rwa [this, hevF]
        · have : a = ⟨wV, hwV⟩ := Fin.ext ha_eq
          rw [this, hevV]
          rcases hcases with ⟨_, _, rfl⟩ | ⟨_, hneg, _⟩ | ⟨_, _, rfl⟩ | ⟨_, hneg, _⟩
          · exact hVv
          · cases hneg
          · by_cases hu_lt : u < (F.circ n).width
            · simpa [hu_lt] using hVv
            · simp [hu_lt] at hFv
          · cases hneg
    · simp only [↓reduceIte] at hevF
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, Bool.or_eq_true]
      constructor
      · rintro ⟨a, ha, hav⟩
        rcases (hedge_iff a).mp ha with ha_eq | ha_eq
        · left
          have : a = ⟨wF, hwF⟩ := Fin.ext ha_eq
          rwa [this, hevF] at hav
        · right
          have : a = ⟨wV, hwV⟩ := Fin.ext ha_eq
          rw [this, hevV] at hav
          rcases hcases with ⟨_, hneg, _⟩ | ⟨_, _, rfl⟩ | ⟨_, hneg, _⟩ | ⟨_, _, rfl⟩
          · cases hneg
          · exact hav
          · cases hneg
          · by_cases hu_lt : u < (F.circ n).width
            · simpa [hu_lt] using hav
            · simp [hu_lt] at hav
      · intro hor
        rcases hor with hFv | hVv
        · exact ⟨⟨wF, hwF⟩, (hedge_iff ⟨wF, hwF⟩).mpr (Or.inl rfl), by rwa [hevF]⟩
        · rcases hcases with ⟨_, hneg, _⟩ | ⟨_, _, rfl⟩ | ⟨_, hneg, _⟩ | ⟨_, _, rfl⟩
          · cases hneg
          · exact ⟨⟨wV, hwV⟩, (hedge_iff ⟨wV, hwV⟩).mpr (Or.inr rfl), by rwa [hevV]⟩
          · cases hneg
          · by_cases hu_lt : u < (F.circ n).width
            · exact ⟨⟨wV, hwV⟩, (hedge_iff ⟨wV, hwV⟩).mpr (Or.inr rfl),
                by simpa [hevV, hu_lt] using hVv⟩
            · exact ⟨⟨wF, hwF⟩, (hedge_iff ⟨wF, hwF⟩).mpr (Or.inl rfl),
                by simp [hevF, hu_lt]⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h10
    exact hedge_eval 10 (S.const_lt_two_pow_chunkB n (by omega)) false 8
      (Or.inl ⟨rfl, rfl, rfl⟩) h10
  · intro h11
    exact hedge_eval 11 (S.const_lt_two_pow_chunkB n (by omega)) true 8
      (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) h11
  · intro h12
    exact hedge_eval 12 (S.const_lt_two_pow_chunkB n (by omega)) false 9
      (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) h12
  · intro h13
    exact hedge_eval 13 (S.const_lt_two_pow_chunkB n (by omega)) true 9
      (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) h13

end Papers.lipics_mfcs_2024_10

