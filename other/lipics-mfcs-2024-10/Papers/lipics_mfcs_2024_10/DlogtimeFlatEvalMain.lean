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

public import «Papers».lipics_mfcs_2024_10.DlogtimeFlatEvalLayers

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Top-Level Circuit Evaluation for `foToDlogFam` (`DlogtimeFlatEvalMain`)

Completes the correctness proof for `FOUniformSpec.foToDlogFam`:
- `evalLayer_step_18_19`: strict `.maj` and negated `.maj` simulation at `step = 1`
  (`allowMaj = true`).
- `evalLayer_step_20_25`: gate-type masking at `step = 2`.
- `evalLayer_step_8_9`: dual-rail outputs at `step = 3`.
- `evalLayer_F_induction`: inductive agreement of stages `8, 9` with `(F.circ n).evalLayer`.
- `foToDlogFam_computes`: `(S.foToDlogFam allowMaj).Computes f` whenever `S.Matches F`,
  `F.Computes f`, and `allowMaj = true ∨ F.IsPureAC`.
-/

public section

namespace Papers.lipics_mfcs_2024_10

open Finset

private theorem evalLayer_succ_and {m : ℕ} (C : LayeredCircuit m) (x : Fin m → Bool)
    {ℓ : ℕ} (hℓ : ℓ < C.depth) (v : Fin C.width) (hg : C.gateLayer ⟨ℓ, hℓ⟩ v = .and) :
    C.evalLayer x (ℓ + 1) v =
      decide (∀ a : Fin C.width, C.edge ⟨ℓ, hℓ⟩ a v = true → C.evalLayer x ℓ a = true) := by
  dsimp only [LayeredCircuit.evalLayer]; simp only [hℓ, ↓reduceDIte, hg]

private theorem evalLayer_succ_or {m : ℕ} (C : LayeredCircuit m) (x : Fin m → Bool)
    {ℓ : ℕ} (hℓ : ℓ < C.depth) (v : Fin C.width) (hg : C.gateLayer ⟨ℓ, hℓ⟩ v = .or) :
    C.evalLayer x (ℓ + 1) v =
      decide (∃ a : Fin C.width, C.edge ⟨ℓ, hℓ⟩ a v = true ∧ C.evalLayer x ℓ a = true) := by
  dsimp only [LayeredCircuit.evalLayer]; simp only [hℓ, ↓reduceDIte, hg]

private theorem evalLayer_step_18_19 {p : ℕ} {F : LayeredCircuitFam p}
    (S : FOUniformSpec p F.depth F.deg) (hM : S.Matches F)
    (n : ℕ) (x : Fin (p * n) → Bool) (eF : Fin F.depth)
    (ih8 : ∀ u < 2 ^ (S.expFm * (binLen n + 2)),
      ∀ hw : expWire S n 8 0 0 u 0 (fun _ ↦ 0) < ((S.foToDlogFam true).circ n).width,
        ((S.foToDlogFam true).circ n).evalLayer x (S.maxFlatHeight + 2 + 4 * eF.1)
            ⟨expWire S n 8 0 0 u 0 (fun _ ↦ 0), hw⟩ =
          if hu : u < (F.circ n).width then (F.circ n).evalLayer x eF.1 ⟨u, hu⟩ else false)
    (ih9 : ∀ u < 2 ^ (S.expFm * (binLen n + 2)),
      ∀ hw : expWire S n 9 0 0 u 0 (fun _ ↦ 0) < ((S.foToDlogFam true).circ n).width,
        ((S.foToDlogFam true).circ n).evalLayer x (S.maxFlatHeight + 2 + 4 * eF.1)
            ⟨expWire S n 9 0 0 u 0 (fun _ ↦ 0), hw⟩ =
          if hu : u < (F.circ n).width then !((F.circ n).evalLayer x eF.1 ⟨u, hu⟩) else false)
    {w : ℕ} (hw_lt : w < (F.circ n).width) :
    let ℓ2 := S.maxFlatHeight + 2 + 4 * eF.1 + 2
    let eIdx : Fin (F.circ n).depth := ⟨eF.1, (F.hdepth n).symm ▸ eF.2⟩
    let prevF := (F.circ n).evalLayer x eF.1
    let inputsF := (Finset.univ : Finset (Fin (F.circ n).width)).filter
      (fun u ↦ (F.circ n).edge eIdx u ⟨w, hw_lt⟩ = true)
    let onesF := inputsF.filter (fun u ↦ prevF u = true)
    let majVal := decide (inputsF.card < 2 * onesF.card)
    (∀ h18 : expWire S n 18 0 0 w 0 (fun _ ↦ 0) < ((S.foToDlogFam true).circ n).width,
      ((S.foToDlogFam true).circ n).evalLayer x ℓ2
          ⟨expWire S n 18 0 0 w 0 (fun _ ↦ 0), h18⟩ = majVal) ∧
    (∀ h19 : expWire S n 19 0 0 w 0 (fun _ ↦ 0) < ((S.foToDlogFam true).circ n).width,
      ((S.foToDlogFam true).circ n).evalLayer x ℓ2
          ⟨expWire S n 19 0 0 w 0 (fun _ ↦ 0), h19⟩ = !majVal) := by
  set H := S.maxFlatHeight
  set B := S.expFm * (binLen n + 2)
  set ℓ1 := H + 2 + 4 * eF.1 + 1
  set eIdx : Fin (F.circ n).depth := ⟨eF.1, (F.hdepth n).symm ▸ eF.2⟩
  set prevF := (F.circ n).evalLayer x eF.1
  set inputsF := (Finset.univ : Finset (Fin (F.circ n).width)).filter
    (fun u ↦ (F.circ n).edge eIdx u ⟨w, hw_lt⟩ = true)
  set onesF := inputsF.filter (fun u ↦ prevF u = true)
  have hw_lt_B : (F.circ n).width < 2 ^ B := width_lt_two_pow_chunkB S n
  have hwB : w < 2 ^ B := lt_trans hw_lt hw_lt_B
  have hℓ1_exp : ℓ1 < ((S.foToDlogFam true).circ n).depth := by
    dsimp [FOUniformSpec.foToDlogFam, FOUniformSpec.expDepth, ℓ1, H]; omega
  have hℓ1_not_lt : ¬(ℓ1 < H) := by dsimp [ℓ1]; omega
  have hℓ1_ne_H : ℓ1 ≠ H := by dsimp [ℓ1]; omega
  have hℓ1_ne_H1 : ℓ1 ≠ H + 1 := by dsimp [ℓ1]; omega
  have hℓ1_lt_tot : ℓ1 < H + 2 + 4 * F.depth := by dsimp [ℓ1]; omega
  have hstep1 : (ℓ1 - (H + 2)) % 4 = 1 := by dsimp [ℓ1]; omega
  dsimp only [H] at hℓ1_not_lt hℓ1_ne_H hℓ1_ne_H1 hℓ1_lt_tot hstep1
  have h0 : 0 < 2 ^ B := Nat.two_pow_pos _
  have h10B : 10 < 2 ^ B := S.const_lt_two_pow_chunkB n (by omega)
  have h11B : 11 < 2 ^ B := S.const_lt_two_pow_chunkB n (by omega)
  have h12B : 12 < 2 ^ B := S.const_lt_two_pow_chunkB n (by omega)
  have h13B : 13 < 2 ^ B := S.const_lt_two_pow_chunkB n (by omega)
  have h18B : 18 < 2 ^ B := S.const_lt_two_pow_chunkB n (by omega)
  have h19B : 19 < 2 ^ B := S.const_lt_two_pow_chunkB n (by omega)
  have h3B : 3 < 2 ^ B := S.const_lt_two_pow_chunkB n (by omega)
  have hℓ2_eq : S.maxFlatHeight + 2 + 4 * eF.1 + 2 = ℓ1 + 1 := by dsimp [ℓ1, H]
  have hinputsF_sum : inputsF.card =
      ∑ u ∈ Finset.range (2 ^ B),
        if hu : u < (F.circ n).width then
          if (F.circ n).edge eIdx ⟨u, hu⟩ ⟨w, hw_lt⟩ = true then 1 else 0
        else 0 := by
    rw [Finset.card_filter]
    have hfin_sum :
        (∑ i : Fin (F.circ n).width,
          if (F.circ n).edge eIdx i ⟨w, hw_lt⟩ = true then 1 else 0) =
        ∑ u ∈ Finset.range (F.circ n).width,
          if hu : u < (F.circ n).width then
            if (F.circ n).edge eIdx ⟨u, hu⟩ ⟨w, hw_lt⟩ = true then 1 else 0
          else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      simp [i.2]
    rw [hfin_sum]
    refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono (le_of_lt hw_lt_B))
      (fun u hu ↦ ?_) (fun u hu ↦ ?_)
    · simp only [Finset.mem_sdiff, Finset.mem_range, not_lt] at hu
      simp [show ¬(u < (F.circ n).width) by omega]
    · simp only [Finset.mem_range] at hu
      simp [hu]
  have honesF_sum : onesF.card =
      ∑ u ∈ Finset.range (2 ^ B),
        if hu : u < (F.circ n).width then
          if ((F.circ n).edge eIdx ⟨u, hu⟩ ⟨w, hw_lt⟩ = true &&
              prevF ⟨u, hu⟩ = true) then 1 else 0
        else 0 := by
    have hones_eq : onesF = (Finset.univ : Finset (Fin (F.circ n).width)).filter
        (fun u ↦ (F.circ n).edge eIdx u ⟨w, hw_lt⟩ = true ∧ prevF u = true) := by
      ext u; simp [onesF, inputsF]
    rw [hones_eq, Finset.card_filter]
    have hfin_sum :
        (∑ i : Fin (F.circ n).width,
          if (F.circ n).edge eIdx i ⟨w, hw_lt⟩ = true ∧ prevF i = true then 1 else 0) =
        ∑ u ∈ Finset.range (F.circ n).width,
          if hu : u < (F.circ n).width then
            if ((F.circ n).edge eIdx ⟨u, hu⟩ ⟨w, hw_lt⟩ = true &&
                prevF ⟨u, hu⟩ = true) then 1 else 0
          else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      simp [i.2]
    rw [hfin_sum]
    refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono (le_of_lt hw_lt_B))
      (fun u hu ↦ ?_) (fun u hu ↦ ?_)
    · simp only [Finset.mem_sdiff, Finset.mem_range, not_lt] at hu
      simp [show ¬(u < (F.circ n).width) by omega]
    · simp only [Finset.mem_range] at hu
      simp [hu]
  constructor
  · intro h18
    have hw_pow := expWire_lt_pow S n h18B h0 h0 hwB h0 (fun _ ↦ h0)
    have hst18 := binChunk_expWire_stage S n h18B h0 h0 hwB h0 (fun _ ↦ h0)
    have hc0_18 := binChunk_expWire_0 S n h18B h0 h0 hwB h0 (fun _ ↦ h0)
    have hzs18 := zerosIco_expWire S n (lo := 1) h18B h0 h0 hwB h0 (fun _ ↦ h0) le_rfl
      (fun _ _ ↦ by omega) (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    have hgate18 : ((S.foToDlogFam true).circ n).gateLayer ⟨ℓ1, hℓ1_exp⟩
        ⟨expWire S n 18 0 0 w 0 (fun _ ↦ 0), h18⟩ = .maj := by
      dsimp only [FOUniformSpec.foToDlogFam, FOUniformSpec.expGateLayer]
      simp only [hw_pow, ↓reduceIte, hℓ1_not_lt, hℓ1_ne_H, hℓ1_ne_H1, hℓ1_lt_tot, hstep1,
        hst18, hzs18]
      simp
    let f18 : Bool × Fin (2 ^ B) → Fin ((S.foToDlogFam true).circ n).width := fun p ↦
      ⟨expWire S n (if p.1 then 11 else 10) 0 0 p.2.1 w (fun _ ↦ 0),
        expWire_lt_width_of S n (by cases p.1 <;> assumption) h0 h0 p.2.2 hwB⟩
    have hf18_inj : Function.Injective f18 := by
      rintro ⟨b₁, u₁⟩ ⟨b₂, u₂⟩ h
      have hv := congrArg Fin.val h
      have hst_eq := congrArg (fun z ↦ binChunk z B S.slotStage) hv
      have hu_eq := congrArg (fun z ↦ binChunk z B 0) hv
      dsimp only [f18] at hst_eq hu_eq
      rw [binChunk_expWire_stage S n (by cases b₁ <;> assumption) h0 h0 u₁.2 hwB (fun _ ↦ h0),
        binChunk_expWire_stage S n (by cases b₂ <;> assumption) h0 h0 u₂.2 hwB (fun _ ↦ h0)]
        at hst_eq
      rw [binChunk_expWire_0 S n (by cases b₁ <;> assumption) h0 h0 u₁.2 hwB (fun _ ↦ h0),
        binChunk_expWire_0 S n (by cases b₂ <;> assumption) h0 h0 u₂.2 hwB (fun _ ↦ h0)]
        at hu_eq
      have hb : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> simp_all
      exact Prod.ext hb (Fin.ext hu_eq)
    have hedge18 : ∀ a : Fin ((S.foToDlogFam true).circ n).width,
        ((S.foToDlogFam true).circ n).edge ⟨ℓ1, hℓ1_exp⟩ a
          ⟨expWire S n 18 0 0 w 0 (fun _ ↦ 0), h18⟩ = true ↔
          a ∈ (Finset.univ : Finset (Bool × Fin (2 ^ B))).image f18 := by
      intro a
      have hlhs : ((S.foToDlogFam true).circ n).edge ⟨ℓ1, hℓ1_exp⟩ a
          ⟨expWire S n 18 0 0 w 0 (fun _ ↦ 0), h18⟩ = true ↔
          (a.1 < 2 ^ (S.slotCount * (S.expFm * (binLen n + 2))) ∧
            ((binChunk a.1 (S.expFm * (binLen n + 2)) S.slotStage = 10 ∨
              binChunk a.1 (S.expFm * (binLen n + 2)) S.slotStage = 11) ∧
              binChunk a.1 (S.expFm * (binLen n + 2)) 1 = w) ∧
            FOUniformSpec.zerosIco (S.expFm * (binLen n + 2)) 2 S.slotStage a.1 = true) := by
        dsimp only [FOUniformSpec.foToDlogFam, FOUniformSpec.expEdge]
        simp only [hw_pow, and_true, hℓ1_not_lt, hℓ1_ne_H, hℓ1_ne_H1, hℓ1_lt_tot, ↓reduceIte,
          hstep1, hst18, hzs18, hc0_18, FOUniformSpec.isPassthroughStage]
        by_cases ha_pow : a.1 < 2 ^ (S.slotCount * (S.expFm * (binLen n + 2)))
        · simp [ha_pow]
        · simp [ha_pow]
      rw [hlhs, Finset.mem_image]
      simp only [Finset.mem_univ, true_and]
      by_cases ha_pow : a.1 < 2 ^ (S.slotCount * (S.expFm * (binLen n + 2)))
      · simp only [ha_pow, true_and]
        constructor
        · rintro ⟨⟨hstA, ha1⟩, hza⟩
          have hmk : ∀ st, binChunk a.1 (S.expFm * (binLen n + 2)) S.slotStage = st →
              a.1 = expWire S n st 0 0 (binChunk a.1 (S.expFm * (binLen n + 2)) 0) w
                (fun _ ↦ 0) := fun st hst ↦
            wire_eq_expWire_of_chunks S n a.1 ha_pow hst
              (zerosIco_elim hza (by dsimp [FOUniformSpec.slotF, FOUniformSpec.slotStage]; omega)
                (by dsimp [FOUniformSpec.slotF, FOUniformSpec.slotStage]; omega))
              (zerosIco_elim hza (by dsimp [FOUniformSpec.slotSub, FOUniformSpec.slotStage]; omega)
                (by dsimp [FOUniformSpec.slotSub, FOUniformSpec.slotStage]; omega))
              rfl ha1 (fun j hj ↦ zerosIco_elim hza (by omega)
                (by dsimp [FOUniformSpec.slotSub, FOUniformSpec.slotStage] at *; omega))
          rcases hstA with hstA | hstA
          · exact ⟨(false, ⟨binChunk a.1 _ 0, binChunk_lt_two_pow _ _ _⟩),
              Fin.ext (hmk 10 hstA).symm⟩
          · exact ⟨(true, ⟨binChunk a.1 _ 0, binChunk_lt_two_pow _ _ _⟩),
              Fin.ext (hmk 11 hstA).symm⟩
        · rintro ⟨⟨b, u⟩, rfl⟩
          dsimp [f18]
          have hst_b : (if b then 11 else 10) < 2 ^ B := by cases b <;> assumption
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · rw [binChunk_expWire_stage S n hst_b h0 h0 u.2 hwB (fun _ ↦ h0)]
            cases b <;> simp
          · exact binChunk_expWire_1 S n hst_b h0 h0 u.2 hwB (fun _ ↦ h0)
          · exact zerosIco_expWire S n hst_b h0 h0 u.2 hwB (fun _ ↦ h0) le_rfl
              (fun _ _ ↦ by omega) (fun _ _ ↦ by omega)
              (fun _ _ _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      · simp only [ha_pow, false_and, false_iff, not_exists]
        rintro ⟨b, u⟩ heq
        have hst_b : (if b then 11 else 10) < 2 ^ B := by cases b <;> assumption
        have hlt := expWire_lt_pow S n hst_b h0 h0 u.2 hwB (fun _ ↦ h0)
        have hv := congrArg Fin.val heq
        dsimp [f18] at hv
        omega
    set inputs18 := (Finset.univ : Finset (Fin ((S.foToDlogFam true).circ n).width)).filter
      (fun a ↦ ((S.foToDlogFam true).circ n).edge ⟨ℓ1, hℓ1_exp⟩ a
        ⟨expWire S n 18 0 0 w 0 (fun _ ↦ 0), h18⟩ = true)
    have hinputs18_eq : inputs18 = (Finset.univ : Finset (Bool × Fin (2 ^ B))).image f18 := by
      ext a; simp only [inputs18, Finset.mem_filter, Finset.mem_univ, true_and]; exact hedge18 a
    have hinputs18_card : inputs18.card = 2 * 2 ^ B := by
      rw [hinputs18_eq, Finset.card_image_of_injective _ hf18_inj, Finset.card_univ,
        Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    set prev := ((S.foToDlogFam true).circ n).evalLayer x ℓ1
    set ones18 := inputs18.filter (fun a ↦ prev a = true)
    have hones18_card : ones18.card =
        ∑ u ∈ Finset.range (2 ^ B),
          ((if (let edgeUW := if h : u < (F.circ n).width ∧ w < (F.circ n).width then
                  (F.circ n).edge eIdx ⟨u, h.1⟩ ⟨w, h.2⟩ else false
                let valU := if h : u < (F.circ n).width then prevF ⟨u, h⟩ else false
                edgeUW && valU) then 1 else 0) +
           (if (let edgeUW := if h : u < (F.circ n).width ∧ w < (F.circ n).width then
                  (F.circ n).edge eIdx ⟨u, h.1⟩ ⟨w, h.2⟩ else false
                let valU := if h : u < (F.circ n).width then prevF ⟨u, h⟩ else false
                !edgeUW || valU) then 1 else 0)) := by
      rw [Finset.card_filter, hinputs18_eq, Finset.sum_image (fun x _ y _ hxy ↦ hf18_inj hxy)]
      simp only [Fintype.sum_prod_type, Fintype.sum_bool]
      rw [add_comm, ← Finset.sum_add_distrib]
      have hfin_u : (∑ x : Fin (2 ^ B),
            ((if prev (f18 (false, x)) = true then 1 else 0) +
             if prev (f18 (true, x)) = true then 1 else 0)) =
          ∑ u ∈ Finset.range (2 ^ B),
            if hu : u < 2 ^ B then
              ((if prev (f18 (false, ⟨u, hu⟩)) = true then 1 else 0) +
               if prev (f18 (true, ⟨u, hu⟩)) = true then 1 else 0)
            else 0 := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl (fun i _ ↦ by simp [i.2])
      rw [hfin_u]
      refine Finset.sum_congr rfl (fun u hu ↦ ?_)
      rw [Finset.mem_range] at hu
      simp only [hu, ↓reduceDIte]
      have hw10 : expWire S n 10 0 0 u w (fun _ ↦ 0) < ((S.foToDlogFam true).circ n).width :=
        expWire_lt_width_of S n h10B h0 h0 hu hwB
      have hw11 : expWire S n 11 0 0 u w (fun _ ↦ 0) < ((S.foToDlogFam true).circ n).width :=
        expWire_lt_width_of S n h11B h0 h0 hu hwB
      have h10 := (evalLayer_step_10_13 true S hM n x eF ih8 ih9 u w hu hwB).1 hw10
      have h11 := (evalLayer_step_10_13 true S hM n x eF ih8 ih9 u w hu hwB).2.1 hw11
      have hf18_0 : f18 (false, ⟨u, hu⟩) = ⟨expWire S n 10 0 0 u w (fun _ ↦ 0), hw10⟩ := rfl
      have hf18_1 : f18 (true, ⟨u, hu⟩) = ⟨expWire S n 11 0 0 u w (fun _ ↦ 0), hw11⟩ := rfl
      simp only [prev, hf18_0, hf18_1, ℓ1, H]
      rw [h10, h11]
    have hsum_id :
        ones18.card + inputsF.card = 2 ^ B + 2 * onesF.card := by
      rw [hones18_card, hinputsF_sum, honesF_sum, Finset.mul_sum]
      have hconst : 2 ^ B = ∑ _u ∈ Finset.range (2 ^ B), (1 : ℕ) := by simp
      conv_rhs => lhs; rw [hconst]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun u _ ↦ ?_)
      by_cases hu : u < (F.circ n).width
      · simp only [hu, hw_lt, and_self, ↓reduceDIte]
        cases (F.circ n).edge eIdx ⟨u, hu⟩ ⟨w, hw_lt⟩ <;> cases prevF ⟨u, hu⟩ <;> simp
      · simp [hu]
    rw [hℓ2_eq]
    dsimp only [LayeredCircuit.evalLayer]
    simp only [hℓ1_exp, ↓reduceDIte, hgate18]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    change inputs18.card < 2 * ones18.card ↔ inputsF.card < 2 * onesF.card
    rw [hinputs18_card]
    omega
  · intro h19
    have hw_pow := expWire_lt_pow S n h19B h0 h0 hwB h0 (fun _ ↦ h0)
    have hst19 := binChunk_expWire_stage S n h19B h0 h0 hwB h0 (fun _ ↦ h0)
    have hc0_19 := binChunk_expWire_0 S n h19B h0 h0 hwB h0 (fun _ ↦ h0)
    have hzs19 := zerosIco_expWire S n (lo := 1) h19B h0 h0 hwB h0 (fun _ ↦ h0) le_rfl
      (fun _ _ ↦ by omega) (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    have hgate19 : ((S.foToDlogFam true).circ n).gateLayer ⟨ℓ1, hℓ1_exp⟩
        ⟨expWire S n 19 0 0 w 0 (fun _ ↦ 0), h19⟩ = .maj := by
      dsimp only [FOUniformSpec.foToDlogFam, FOUniformSpec.expGateLayer]
      simp only [hw_pow, ↓reduceIte, hℓ1_not_lt, hℓ1_ne_H, hℓ1_ne_H1, hℓ1_lt_tot, hstep1,
        hst19, hzs19]
      simp
    let f19 : Bool × Fin (2 ^ B) → Fin ((S.foToDlogFam true).circ n).width := fun p ↦
      ⟨expWire S n (if p.1 then 13 else 12) 0 0 p.2.1 w (fun _ ↦ 0),
        expWire_lt_width_of S n (by cases p.1 <;> assumption) h0 h0 p.2.2 hwB⟩
    let w3 : Fin ((S.foToDlogFam true).circ n).width :=
      ⟨expWire S n 3 0 0 0 0 (fun _ ↦ 0), expWire_lt_width_of S n h3B h0 h0 h0 h0⟩
    have hf19_inj : Function.Injective f19 := by
      rintro ⟨b₁, u₁⟩ ⟨b₂, u₂⟩ h
      have hv := congrArg Fin.val h
      have hst_eq := congrArg (fun z ↦ binChunk z B S.slotStage) hv
      have hu_eq := congrArg (fun z ↦ binChunk z B 0) hv
      dsimp only [f19] at hst_eq hu_eq
      rw [binChunk_expWire_stage S n (by cases b₁ <;> assumption) h0 h0 u₁.2 hwB (fun _ ↦ h0),
        binChunk_expWire_stage S n (by cases b₂ <;> assumption) h0 h0 u₂.2 hwB (fun _ ↦ h0)]
        at hst_eq
      rw [binChunk_expWire_0 S n (by cases b₁ <;> assumption) h0 h0 u₁.2 hwB (fun _ ↦ h0),
        binChunk_expWire_0 S n (by cases b₂ <;> assumption) h0 h0 u₂.2 hwB (fun _ ↦ h0)]
        at hu_eq
      have hb : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> simp_all
      exact Prod.ext hb (Fin.ext hu_eq)
    have hw3_not_mem : w3 ∉ (Finset.univ : Finset (Bool × Fin (2 ^ B))).image f19 := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      rintro ⟨b, u⟩ heq
      have hst_eq := congrArg (fun z ↦ binChunk z.1 B S.slotStage) heq
      dsimp only [f19, w3] at hst_eq
      rw [binChunk_expWire_stage S n (by cases b <;> assumption) h0 h0 u.2 hwB (fun _ ↦ h0),
        binChunk_expWire_stage S n h3B h0 h0 h0 h0 (fun _ ↦ h0)] at hst_eq
      cases b <;> simp at hst_eq
    have hedge19 : ∀ a : Fin ((S.foToDlogFam true).circ n).width,
        ((S.foToDlogFam true).circ n).edge ⟨ℓ1, hℓ1_exp⟩ a
          ⟨expWire S n 19 0 0 w 0 (fun _ ↦ 0), h19⟩ = true ↔
          a = w3 ∨ a ∈ (Finset.univ : Finset (Bool × Fin (2 ^ B))).image f19 := by
      intro a
      have hlhs19 : ((S.foToDlogFam true).circ n).edge ⟨ℓ1, hℓ1_exp⟩ a
          ⟨expWire S n 19 0 0 w 0 (fun _ ↦ 0), h19⟩ = true ↔
          (a.1 < 2 ^ (S.slotCount * (S.expFm * (binLen n + 2))) ∧
            ((((binChunk a.1 (S.expFm * (binLen n + 2)) S.slotStage = 12 ∨
                binChunk a.1 (S.expFm * (binLen n + 2)) S.slotStage = 13) ∧
                binChunk a.1 (S.expFm * (binLen n + 2)) 1 = w) ∧
              FOUniformSpec.zerosIco (S.expFm * (binLen n + 2)) 2 S.slotStage a.1 = true) ∨
             (binChunk a.1 (S.expFm * (binLen n + 2)) S.slotStage = 3 ∧
              FOUniformSpec.zerosIco (S.expFm * (binLen n + 2)) 0 S.slotStage a.1 = true))) := by
        dsimp only [FOUniformSpec.foToDlogFam, FOUniformSpec.expEdge]
        simp only [hw_pow, and_true, hℓ1_not_lt, hℓ1_ne_H, hℓ1_ne_H1, hℓ1_lt_tot, ↓reduceIte,
          hstep1, hst19, hzs19, hc0_19, FOUniformSpec.isPassthroughStage]
        by_cases ha_pow : a.1 < 2 ^ (S.slotCount * (S.expFm * (binLen n + 2)))
        · simp [ha_pow]
        · simp [ha_pow]
      rw [hlhs19, Finset.mem_image]
      simp only [Finset.mem_univ, true_and]
      by_cases ha_pow : a.1 < 2 ^ (S.slotCount * (S.expFm * (binLen n + 2)))
      · simp only [ha_pow, true_and]
        constructor
        · rintro (⟨⟨hstA, ha1⟩, hza⟩ | ⟨hstA, hza⟩)
          · have hmk : ∀ st, binChunk a.1 (S.expFm * (binLen n + 2)) S.slotStage = st →
                a.1 = expWire S n st 0 0 (binChunk a.1 (S.expFm * (binLen n + 2)) 0) w
                  (fun _ ↦ 0) := fun st hst ↦
              wire_eq_expWire_of_chunks S n a.1 ha_pow hst
                (zerosIco_elim hza (by dsimp [FOUniformSpec.slotF, FOUniformSpec.slotStage]; omega)
                  (by dsimp [FOUniformSpec.slotF, FOUniformSpec.slotStage]; omega))
                (zerosIco_elim hza
                  (by dsimp [FOUniformSpec.slotSub, FOUniformSpec.slotStage]; omega)
                  (by dsimp [FOUniformSpec.slotSub, FOUniformSpec.slotStage]; omega))
                rfl ha1 (fun j hj ↦ zerosIco_elim hza (by omega)
                  (by dsimp [FOUniformSpec.slotSub, FOUniformSpec.slotStage] at *; omega))
            rcases hstA with hstA | hstA
            · exact Or.inr ⟨(false, ⟨binChunk a.1 _ 0, binChunk_lt_two_pow _ _ _⟩),
                Fin.ext (hmk 12 hstA).symm⟩
            · exact Or.inr ⟨(true, ⟨binChunk a.1 _ 0, binChunk_lt_two_pow _ _ _⟩),
                Fin.ext (hmk 13 hstA).symm⟩
          · left; apply Fin.ext; dsimp [w3]
            exact wire_eq_expWire_of_chunks S n a.1 ha_pow hstA
              (zerosIco_elim hza (by dsimp [FOUniformSpec.slotF, FOUniformSpec.slotStage]; omega)
                (by dsimp [FOUniformSpec.slotF, FOUniformSpec.slotStage]; omega))
              (zerosIco_elim hza (by dsimp [FOUniformSpec.slotSub, FOUniformSpec.slotStage]; omega)
                (by dsimp [FOUniformSpec.slotSub, FOUniformSpec.slotStage]; omega))
              (zerosIco_elim hza (by omega) (by dsimp [FOUniformSpec.slotStage]; omega))
              (zerosIco_elim hza (by omega) (by dsimp [FOUniformSpec.slotStage]; omega))
              (fun j hj ↦ zerosIco_elim hza (by omega)
                (by dsimp [FOUniformSpec.slotSub, FOUniformSpec.slotStage] at *; omega))
        · rintro (rfl | ⟨⟨b, u⟩, rfl⟩)
          · right; dsimp [w3]
            exact ⟨binChunk_expWire_stage S n h3B h0 h0 h0 h0 (fun _ ↦ h0),
              zerosIco_expWire S n h3B h0 h0 h0 h0 (fun _ ↦ h0) le_rfl
                (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
                (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)⟩
          · left; dsimp [f19]
            have hst_b : (if b then 13 else 12) < 2 ^ B := by cases b <;> assumption
            refine ⟨⟨?_, ?_⟩, ?_⟩
            · rw [binChunk_expWire_stage S n hst_b h0 h0 u.2 hwB (fun _ ↦ h0)]
              cases b <;> simp
            · exact binChunk_expWire_1 S n hst_b h0 h0 u.2 hwB (fun _ ↦ h0)
            · exact zerosIco_expWire S n hst_b h0 h0 u.2 hwB (fun _ ↦ h0) le_rfl
                (fun _ _ ↦ by omega) (fun _ _ ↦ by omega)
                (fun _ _ _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      · simp only [ha_pow, false_and, false_iff]
        rintro (rfl | ⟨⟨b, u⟩, heq⟩)
        · dsimp [w3] at ha_pow
          exact ha_pow (expWire_lt_pow S n h3B h0 h0 h0 h0 (fun _ ↦ h0))
        · have hst_b : (if b then 13 else 12) < 2 ^ B := by cases b <;> assumption
          have hlt := expWire_lt_pow S n hst_b h0 h0 u.2 hwB (fun _ ↦ h0)
          have hv := congrArg Fin.val heq
          dsimp [f19] at hv
          omega
    set inputs19 := (Finset.univ : Finset (Fin ((S.foToDlogFam true).circ n).width)).filter
      (fun a ↦ ((S.foToDlogFam true).circ n).edge ⟨ℓ1, hℓ1_exp⟩ a
        ⟨expWire S n 19 0 0 w 0 (fun _ ↦ 0), h19⟩ = true)
    have hinputs19_eq :
        inputs19 = insert w3 ((Finset.univ : Finset (Bool × Fin (2 ^ B))).image f19) := by
      ext a
      simp only [inputs19, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact hedge19 a
    have hinputs19_card : inputs19.card = 2 * 2 ^ B + 1 := by
      rw [hinputs19_eq, Finset.card_insert_of_notMem hw3_not_mem,
        Finset.card_image_of_injective _ hf19_inj, Finset.card_univ,
        Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    set prev := ((S.foToDlogFam true).circ n).evalLayer x ℓ1
    set ones19 := inputs19.filter (fun a ↦ prev a = true)
    have hw3_val : prev w3 = true :=
      evalLayer_stage3 true S n x ℓ1 (by dsimp [ℓ1]; omega) w3.2
    have hones19_card : ones19.card =
        (∑ u ∈ Finset.range (2 ^ B),
          ((if (let edgeUW := if h : u < (F.circ n).width ∧ w < (F.circ n).width then
                  (F.circ n).edge eIdx ⟨u, h.1⟩ ⟨w, h.2⟩ else false
                let valU := if h : u < (F.circ n).width then prevF ⟨u, h⟩ else false
                edgeUW && !valU) then 1 else 0) +
           (if (let edgeUW := if h : u < (F.circ n).width ∧ w < (F.circ n).width then
                  (F.circ n).edge eIdx ⟨u, h.1⟩ ⟨w, h.2⟩ else false
                let valU := if h : u < (F.circ n).width then prevF ⟨u, h⟩ else false
                !edgeUW || !valU) then 1 else 0))) + 1 := by
      rw [Finset.card_filter, hinputs19_eq, Finset.sum_insert hw3_not_mem, hw3_val,
        Finset.sum_image (fun x _ y _ hxy ↦ hf19_inj hxy), add_comm]
      simp only [↓reduceIte]
      refine congrArg (· + 1) ?_
      simp only [Fintype.sum_prod_type, Fintype.sum_bool]
      rw [add_comm, ← Finset.sum_add_distrib]
      have hfin_u : (∑ x : Fin (2 ^ B),
            ((if prev (f19 (false, x)) = true then 1 else 0) +
             if prev (f19 (true, x)) = true then 1 else 0)) =
          ∑ u ∈ Finset.range (2 ^ B),
            if hu : u < 2 ^ B then
              ((if prev (f19 (false, ⟨u, hu⟩)) = true then 1 else 0) +
               if prev (f19 (true, ⟨u, hu⟩)) = true then 1 else 0)
            else 0 := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl (fun i _ ↦ by simp [i.2])
      rw [hfin_u]
      refine Finset.sum_congr rfl (fun u hu ↦ ?_)
      rw [Finset.mem_range] at hu
      simp only [hu, ↓reduceDIte]
      have hw12 : expWire S n 12 0 0 u w (fun _ ↦ 0) < ((S.foToDlogFam true).circ n).width :=
        expWire_lt_width_of S n h12B h0 h0 hu hwB
      have hw13 : expWire S n 13 0 0 u w (fun _ ↦ 0) < ((S.foToDlogFam true).circ n).width :=
        expWire_lt_width_of S n h13B h0 h0 hu hwB
      have h12 := (evalLayer_step_10_13 true S hM n x eF ih8 ih9 u w hu hwB).2.2.1 hw12
      have h13 := (evalLayer_step_10_13 true S hM n x eF ih8 ih9 u w hu hwB).2.2.2 hw13
      have hf19_0 : f19 (false, ⟨u, hu⟩) = ⟨expWire S n 12 0 0 u w (fun _ ↦ 0), hw12⟩ := rfl
      have hf19_1 : f19 (true, ⟨u, hu⟩) = ⟨expWire S n 13 0 0 u w (fun _ ↦ 0), hw13⟩ := rfl
      simp only [prev, hf19_0, hf19_1, ℓ1, H]
      rw [h12, h13]
    have hsum_id :
        ones19.card + 2 * onesF.card = 2 ^ B + 1 + inputsF.card := by
      rw [hones19_card, honesF_sum, hinputsF_sum, Finset.mul_sum]
      have hconst : 2 ^ B = ∑ _u ∈ Finset.range (2 ^ B), (1 : ℕ) := by simp
      conv_rhs => lhs; lhs; rw [hconst]
      rw [add_right_comm _ 1 _]
      conv_rhs => rw [add_right_comm _ 1 _]
      refine congrArg (· + 1) ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun u _ ↦ ?_)
      by_cases hu : u < (F.circ n).width
      · simp only [hu, hw_lt, and_self, ↓reduceDIte]
        cases (F.circ n).edge eIdx ⟨u, hu⟩ ⟨w, hw_lt⟩ <;> cases prevF ⟨u, hu⟩ <;> simp
      · simp [hu]
    rw [hℓ2_eq]
    dsimp only [LayeredCircuit.evalLayer]
    simp only [hℓ1_exp, ↓reduceDIte, hgate19]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    change inputs19.card < 2 * ones19.card ↔ ¬inputsF.card < 2 * onesF.card
    rw [hinputs19_card]
    omega

private theorem evalLayer_step_14_17 {p : ℕ} {F : LayeredCircuitFam p}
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
    {w : ℕ} (hw_lt : w < (F.circ n).width) :
    let ℓ2 := S.maxFlatHeight + 2 + 4 * eF.1 + 2
    let eIdx : Fin (F.circ n).depth := ⟨eF.1, (F.hdepth n).symm ▸ eF.2⟩
    let prevF := (F.circ n).evalLayer x eF.1
    let orVal := decide (∃ a : Fin (F.circ n).width,
      (F.circ n).edge eIdx a ⟨w, hw_lt⟩ = true ∧ prevF a = true)
    let andVal := decide (∀ a : Fin (F.circ n).width,
      (F.circ n).edge eIdx a ⟨w, hw_lt⟩ = true → prevF a = true)
    (∀ h14 : expWire S n 14 0 0 w 0 (fun _ ↦ 0) < ((S.foToDlogFam allowMaj).circ n).width,
      ((S.foToDlogFam allowMaj).circ n).evalLayer x ℓ2
          ⟨expWire S n 14 0 0 w 0 (fun _ ↦ 0), h14⟩ = orVal) ∧
    (∀ h15 : expWire S n 15 0 0 w 0 (fun _ ↦ 0) < ((S.foToDlogFam allowMaj).circ n).width,
      ((S.foToDlogFam allowMaj).circ n).evalLayer x ℓ2
          ⟨expWire S n 15 0 0 w 0 (fun _ ↦ 0), h15⟩ = andVal) ∧
    (∀ h16 : expWire S n 16 0 0 w 0 (fun _ ↦ 0) < ((S.foToDlogFam allowMaj).circ n).width,
      ((S.foToDlogFam allowMaj).circ n).evalLayer x ℓ2
          ⟨expWire S n 16 0 0 w 0 (fun _ ↦ 0), h16⟩ = !andVal) ∧
    (∀ h17 : expWire S n 17 0 0 w 0 (fun _ ↦ 0) < ((S.foToDlogFam allowMaj).circ n).width,
      ((S.foToDlogFam allowMaj).circ n).evalLayer x ℓ2
          ⟨expWire S n 17 0 0 w 0 (fun _ ↦ 0), h17⟩ = !orVal) := by
  set H := S.maxFlatHeight
  set B := S.expFm * (binLen n + 2)
  set ℓ1 := H + 2 + 4 * eF.1 + 1
  set eIdx : Fin (F.circ n).depth := ⟨eF.1, (F.hdepth n).symm ▸ eF.2⟩
  set prevF := (F.circ n).evalLayer x eF.1
  have hw_lt_B : (F.circ n).width < 2 ^ B := width_lt_two_pow_chunkB S n
  have hwB : w < 2 ^ B := lt_trans hw_lt hw_lt_B
  have hℓ1_exp : ℓ1 < ((S.foToDlogFam allowMaj).circ n).depth := by
    dsimp [FOUniformSpec.foToDlogFam, FOUniformSpec.expDepth, ℓ1, H]; omega
  have hℓ1_not_lt : ¬(ℓ1 < H) := by dsimp [ℓ1]; omega
  have hℓ1_ne_H : ℓ1 ≠ H := by dsimp [ℓ1]; omega
  have hℓ1_ne_H1 : ℓ1 ≠ H + 1 := by dsimp [ℓ1]; omega
  have hℓ1_lt_tot : ℓ1 < H + 2 + 4 * F.depth := by dsimp [ℓ1]; omega
  have hstep1 : (ℓ1 - (H + 2)) % 4 = 1 := by dsimp [ℓ1]; omega
  dsimp only [H] at hℓ1_not_lt hℓ1_ne_H hℓ1_ne_H1 hℓ1_lt_tot hstep1
  have h0 : 0 < 2 ^ B := Nat.two_pow_pos _
  have h10B : 10 < 2 ^ B := S.const_lt_two_pow_chunkB n (by omega)
  have h11B : 11 < 2 ^ B := S.const_lt_two_pow_chunkB n (by omega)
  have h12B : 12 < 2 ^ B := S.const_lt_two_pow_chunkB n (by omega)
  have h13B : 13 < 2 ^ B := S.const_lt_two_pow_chunkB n (by omega)
  have h14B : 14 < 2 ^ B := S.const_lt_two_pow_chunkB n (by omega)
  have h15B : 15 < 2 ^ B := S.const_lt_two_pow_chunkB n (by omega)
  have h16B : 16 < 2 ^ B := S.const_lt_two_pow_chunkB n (by omega)
  have h17B : 17 < 2 ^ B := S.const_lt_two_pow_chunkB n (by omega)
  have hℓ2_eq : S.maxFlatHeight + 2 + 4 * eF.1 + 2 = ℓ1 + 1 := by dsimp [ℓ1, H]
  have hℓ1_def : ℓ1 = S.maxFlatHeight + 2 + 4 * eF.1 + 1 := by dsimp [ℓ1, H]
  have hedge_step1 : ∀ st stA (hst : st < 2 ^ B) (hstA : stA < 2 ^ B)
      (hpair : (st = 14 ∧ stA = 10) ∨ (st = 15 ∧ stA = 11) ∨
               (st = 16 ∧ stA = 12) ∨ (st = 17 ∧ stA = 13))
      (hw : expWire S n st 0 0 w 0 (fun _ ↦ 0) < ((S.foToDlogFam allowMaj).circ n).width)
      (a : Fin ((S.foToDlogFam allowMaj).circ n).width),
      ((S.foToDlogFam allowMaj).circ n).edge ⟨ℓ1, hℓ1_exp⟩ a
          ⟨expWire S n st 0 0 w 0 (fun _ ↦ 0), hw⟩ = true ↔
        ∃ (u : ℕ) (hu : u < 2 ^ B), a.1 = expWire S n stA 0 0 u w (fun _ ↦ 0) := by
    intro st stA hst hstA hpair hw a
    have hw_pow := expWire_lt_pow S n hst h0 h0 hwB h0 (fun _ ↦ h0)
    have hst_ch := binChunk_expWire_stage S n hst h0 h0 hwB h0 (fun _ ↦ h0)
    have hc0 := binChunk_expWire_0 S n hst h0 h0 hwB h0 (fun _ ↦ h0)
    have hzs := zerosIco_expWire S n (lo := 1) hst h0 h0 hwB h0 (fun _ ↦ h0) le_rfl
      (fun _ _ ↦ by omega) (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    dsimp only [FOUniformSpec.foToDlogFam, FOUniformSpec.expEdge, FOUniformSpec.isPassthroughStage]
    simp only [hw_pow, and_true, hℓ1_not_lt, hℓ1_ne_H, hℓ1_ne_H1, hℓ1_lt_tot, ↓reduceIte,
      hstep1, hst_ch, hzs, hc0]
    by_cases ha_pow : a.1 < 2 ^ (S.slotCount * (S.expFm * (binLen n + 2)))
    · dsimp only [B]
      simp only [ha_pow, ↓reduceIte]
      have hst_ne0 : st ≠ 0 := by
        rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
      have hst_ne3 : st ≠ 3 := by
        rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
      simp only [hst_ne0, hst_ne3, false_and, and_false, decide_false, Bool.false_and,
        Bool.false_or]
      have hcond : (decide (binChunk a.1 B S.slotStage = stA ∧ binChunk a.1 B 1 = w) &&
          FOUniformSpec.zerosIco B 2 S.slotStage a.1) = true ↔
          ∃ (u : ℕ) (hu : u < 2 ^ B), a.1 = expWire S n stA 0 0 u w (fun _ ↦ 0) := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨⟨hst_a, ha1⟩, hza⟩
          refine ⟨binChunk a.1 B 0, binChunk_lt_two_pow _ _ _, ?_⟩
          exact wire_eq_expWire_of_chunks S n a.1 ha_pow hst_a
            (zerosIco_elim hza (by dsimp [FOUniformSpec.slotF, FOUniformSpec.slotStage]; omega)
              (by dsimp [FOUniformSpec.slotF, FOUniformSpec.slotStage]; omega))
            (zerosIco_elim hza (by dsimp [FOUniformSpec.slotSub, FOUniformSpec.slotStage]; omega)
              (by dsimp [FOUniformSpec.slotSub, FOUniformSpec.slotStage]; omega))
            rfl ha1 (fun j hj ↦ zerosIco_elim hza (by omega)
              (by dsimp [FOUniformSpec.slotSub, FOUniformSpec.slotStage] at *; omega))
        · rintro ⟨u, hu, ha_eq⟩
          rw [ha_eq]
          exact ⟨⟨binChunk_expWire_stage S n hstA h0 h0 hu hwB (fun _ ↦ h0),
            binChunk_expWire_1 S n hstA h0 h0 hu hwB (fun _ ↦ h0)⟩,
            zerosIco_expWire S n hstA h0 h0 hu hwB (fun _ ↦ h0) le_rfl
              (fun _ _ ↦ by omega) (fun _ _ ↦ by omega) (fun _ _ _ _ ↦ rfl)
              (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)⟩
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simpa using hcond
    · simp only [ha_pow, ↓reduceIte, Bool.false_eq_true, false_iff, not_exists]
      intro u hu heq
      have hlt := expWire_lt_pow S n hstA h0 h0 hu hwB (fun _ ↦ h0)
      omega
  have hgate_step1 : ∀ st (hst : st < 2 ^ B)
      (hw : expWire S n st 0 0 w 0 (fun _ ↦ 0) < ((S.foToDlogFam allowMaj).circ n).width),
      st = 14 ∨ st = 15 ∨ st = 16 ∨ st = 17 →
      ((S.foToDlogFam allowMaj).circ n).gateLayer ⟨ℓ1, hℓ1_exp⟩
          ⟨expWire S n st 0 0 w 0 (fun _ ↦ 0), hw⟩ =
        if st = 14 ∨ st = 16 then .or else .and := by
    intro st hst hw hst_mem
    have hw_pow := expWire_lt_pow S n hst h0 h0 hwB h0 (fun _ ↦ h0)
    have hst_ch := binChunk_expWire_stage S n hst h0 h0 hwB h0 (fun _ ↦ h0)
    have hzs := zerosIco_expWire S n (lo := 1) hst h0 h0 hwB h0 (fun _ ↦ h0) le_rfl
      (fun _ _ ↦ by omega) (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    dsimp only [FOUniformSpec.foToDlogFam, FOUniformSpec.expGateLayer]
    simp only [hw_pow, ↓reduceIte, hℓ1_not_lt, hℓ1_ne_H, hℓ1_ne_H1, hℓ1_lt_tot, hstep1, hst_ch, hzs]
    rcases hst_mem with rfl | rfl | rfl | rfl <;> simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h14
    have hgate14 : ((S.foToDlogFam allowMaj).circ n).gateLayer ⟨ℓ1, hℓ1_exp⟩
        ⟨expWire S n 14 0 0 w 0 (fun _ ↦ 0), h14⟩ = .or := by
      simpa using hgate_step1 14 h14B h14 (Or.inl rfl)
    rw [hℓ2_eq]
    dsimp only [LayeredCircuit.evalLayer]
    simp only [hℓ1_exp, ↓reduceDIte, hgate14]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨a, ha, hav⟩
      obtain ⟨u, hu, ha_eq⟩ := (hedge_step1 14 10 h14B h10B (Or.inl ⟨rfl, rfl⟩) h14 a).mp ha
      have hwu : expWire S n 10 0 0 u w (fun _ ↦ 0) < ((S.foToDlogFam allowMaj).circ n).width :=
        expWire_lt_width_of S n h10B h0 h0 hu hwB
      have ha_fin : a = ⟨expWire S n 10 0 0 u w (fun _ ↦ 0), hwu⟩ := Fin.ext ha_eq
      rw [ha_fin, hℓ1_def,
        (evalLayer_step_10_13 allowMaj S hM n x eF ih8 ih9 u w hu hwB).1 hwu] at hav
      by_cases hu_lt : u < (F.circ n).width
      · simp only [hu_lt, hw_lt, and_self, ↓reduceDIte, Bool.and_eq_true] at hav
        exact ⟨⟨u, hu_lt⟩, by simpa [eIdx] using hav⟩
      · simp [hu_lt] at hav
    · rintro ⟨a, hae, hap⟩
      dsimp only [prevF] at hap
      have haB : a.1 < 2 ^ B := lt_trans a.2 hw_lt_B
      have hwa : expWire S n 10 0 0 a.1 w (fun _ ↦ 0) <
          ((S.foToDlogFam allowMaj).circ n).width := expWire_lt_width_of S n h10B h0 h0 haB hwB
      refine ⟨⟨expWire S n 10 0 0 a.1 w (fun _ ↦ 0), hwa⟩,
        (hedge_step1 14 10 h14B h10B (Or.inl ⟨rfl, rfl⟩) h14 _).mpr ⟨a.1, haB, rfl⟩, ?_⟩
      rw [hℓ1_def, (evalLayer_step_10_13 allowMaj S hM n x eF ih8 ih9 a.1 w haB hwB).1 hwa]
      simp [a.2, hw_lt, hae, hap, eIdx]
  · intro h15
    have hgate15 : ((S.foToDlogFam allowMaj).circ n).gateLayer ⟨ℓ1, hℓ1_exp⟩
        ⟨expWire S n 15 0 0 w 0 (fun _ ↦ 0), h15⟩ = .and := by
      simpa using hgate_step1 15 h15B h15 (Or.inr (Or.inl rfl))
    rw [hℓ2_eq]
    dsimp only [LayeredCircuit.evalLayer]
    simp only [hℓ1_exp, ↓reduceDIte, hgate15]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro hall a hae
      have haB : a.1 < 2 ^ B := lt_trans a.2 hw_lt_B
      have hwa : expWire S n 11 0 0 a.1 w (fun _ ↦ 0) <
          ((S.foToDlogFam allowMaj).circ n).width := expWire_lt_width_of S n h11B h0 h0 haB hwB
      have hres := hall ⟨expWire S n 11 0 0 a.1 w (fun _ ↦ 0), hwa⟩
        ((hedge_step1 15 11 h15B h11B (Or.inr (Or.inl ⟨rfl, rfl⟩)) h15 _).mpr ⟨a.1, haB, rfl⟩)
      rw [hℓ1_def,
        (evalLayer_step_10_13 allowMaj S hM n x eF ih8 ih9 a.1 w haB hwB).2.1 hwa] at hres
      simpa [a.2, hw_lt, hae, eIdx] using hres
    · intro hall a ha
      obtain ⟨u, hu, ha_eq⟩ :=
        (hedge_step1 15 11 h15B h11B (Or.inr (Or.inl ⟨rfl, rfl⟩)) h15 a).mp ha
      have hwu : expWire S n 11 0 0 u w (fun _ ↦ 0) < ((S.foToDlogFam allowMaj).circ n).width :=
        expWire_lt_width_of S n h11B h0 h0 hu hwB
      have ha_fin : a = ⟨expWire S n 11 0 0 u w (fun _ ↦ 0), hwu⟩ := Fin.ext ha_eq
      rw [ha_fin, hℓ1_def,
        (evalLayer_step_10_13 allowMaj S hM n x eF ih8 ih9 u w hu hwB).2.1 hwu]
      by_cases hu_lt : u < (F.circ n).width
      · simp only [hu_lt, hw_lt, and_self, ↓reduceDIte, Bool.or_eq_true, Bool.not_eq_true']
        by_cases hedge : (F.circ n).edge eIdx ⟨u, hu_lt⟩ ⟨w, hw_lt⟩ = true
        · exact Or.inr (hall ⟨u, hu_lt⟩ hedge)
        · exact Or.inl (Bool.eq_false_iff.mpr hedge)
      · simp [hu_lt]
  · intro h16
    have hgate16 : ((S.foToDlogFam allowMaj).circ n).gateLayer ⟨ℓ1, hℓ1_exp⟩
        ⟨expWire S n 16 0 0 w 0 (fun _ ↦ 0), h16⟩ = .or := by
      simpa using hgate_step1 16 h16B h16 (Or.inr (Or.inr (Or.inl rfl)))
    rw [hℓ2_eq]
    dsimp only [LayeredCircuit.evalLayer]
    simp only [hℓ1_exp, ↓reduceDIte, hgate16]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_forall]
    constructor
    · rintro ⟨a, ha, hav⟩
      obtain ⟨u, hu, ha_eq⟩ :=
        (hedge_step1 16 12 h16B h12B (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) h16 a).mp ha
      have hwu : expWire S n 12 0 0 u w (fun _ ↦ 0) < ((S.foToDlogFam allowMaj).circ n).width :=
        expWire_lt_width_of S n h12B h0 h0 hu hwB
      have ha_fin : a = ⟨expWire S n 12 0 0 u w (fun _ ↦ 0), hwu⟩ := Fin.ext ha_eq
      rw [ha_fin, hℓ1_def,
        (evalLayer_step_10_13 allowMaj S hM n x eF ih8 ih9 u w hu hwB).2.2.1 hwu] at hav
      by_cases hu_lt : u < (F.circ n).width
      · simp only [hu_lt, hw_lt, and_self, ↓reduceDIte, Bool.and_eq_true, Bool.not_eq_true'] at hav
        exact ⟨⟨u, hu_lt⟩, by simpa [eIdx] using hav.1, by simp [prevF, hav.2]⟩
      · simp [hu_lt] at hav
    · rintro ⟨a, hae, hap⟩
      dsimp only [prevF] at hap
      have haB : a.1 < 2 ^ B := lt_trans a.2 hw_lt_B
      have hwa : expWire S n 12 0 0 a.1 w (fun _ ↦ 0) <
          ((S.foToDlogFam allowMaj).circ n).width := expWire_lt_width_of S n h12B h0 h0 haB hwB
      refine ⟨⟨expWire S n 12 0 0 a.1 w (fun _ ↦ 0), hwa⟩,
        (hedge_step1 16 12 h16B h12B (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) h16 _).mpr
          ⟨a.1, haB, rfl⟩, ?_⟩
      rw [hℓ1_def, (evalLayer_step_10_13 allowMaj S hM n x eF ih8 ih9 a.1 w haB hwB).2.2.1 hwa]
      simp [a.2, hw_lt, hae, Bool.eq_false_iff.mpr hap, eIdx]
  · intro h17
    have hgate17 : ((S.foToDlogFam allowMaj).circ n).gateLayer ⟨ℓ1, hℓ1_exp⟩
        ⟨expWire S n 17 0 0 w 0 (fun _ ↦ 0), h17⟩ = .and := by
      simpa using hgate_step1 17 h17B h17 (Or.inr (Or.inr (Or.inr rfl)))
    rw [hℓ2_eq]
    dsimp only [LayeredCircuit.evalLayer]
    simp only [hℓ1_exp, ↓reduceDIte, hgate17]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_exists, not_and]
    constructor
    · intro hall a hae hap
      dsimp only [prevF] at hap
      have haB : a.1 < 2 ^ B := lt_trans a.2 hw_lt_B
      have hwa : expWire S n 13 0 0 a.1 w (fun _ ↦ 0) <
          ((S.foToDlogFam allowMaj).circ n).width := expWire_lt_width_of S n h13B h0 h0 haB hwB
      have hres := hall ⟨expWire S n 13 0 0 a.1 w (fun _ ↦ 0), hwa⟩
        ((hedge_step1 17 13 h17B h13B (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) h17 _).mpr
          ⟨a.1, haB, rfl⟩)
      rw [hℓ1_def,
        (evalLayer_step_10_13 allowMaj S hM n x eF ih8 ih9 a.1 w haB hwB).2.2.2 hwa] at hres
      simp [a.2, hw_lt, hae, hap, eIdx] at hres
    · intro hall a ha
      obtain ⟨u, hu, ha_eq⟩ :=
        (hedge_step1 17 13 h17B h13B (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) h17 a).mp ha
      have hwu : expWire S n 13 0 0 u w (fun _ ↦ 0) < ((S.foToDlogFam allowMaj).circ n).width :=
        expWire_lt_width_of S n h13B h0 h0 hu hwB
      have ha_fin : a = ⟨expWire S n 13 0 0 u w (fun _ ↦ 0), hwu⟩ := Fin.ext ha_eq
      rw [ha_fin, hℓ1_def,
        (evalLayer_step_10_13 allowMaj S hM n x eF ih8 ih9 u w hu hwB).2.2.2 hwu]
      by_cases hu_lt : u < (F.circ n).width
      · simp only [hu_lt, hw_lt, and_self, ↓reduceDIte, Bool.or_eq_true, Bool.not_eq_true']
        by_cases hedge : (F.circ n).edge eIdx ⟨u, hu_lt⟩ ⟨w, hw_lt⟩ = true
        · exact Or.inr (Bool.eq_false_iff.mpr (hall ⟨u, hu_lt⟩ hedge))
        · exact Or.inl (Bool.eq_false_iff.mpr hedge)
      · simp [hu_lt]

private theorem wire_eq_expWire_stage_w0 {p depth deg : ℕ}
    (S : FOUniformSpec p depth deg) (n a st w : ℕ)
    (ha_pow : a < 2 ^ (S.slotCount * (S.expFm * (binLen n + 2))))
    (hst : binChunk a (S.expFm * (binLen n + 2)) S.slotStage = st)
    (hza : FOUniformSpec.zerosIco (S.expFm * (binLen n + 2)) 1 S.slotStage a = true)
    (ha0 : binChunk a (S.expFm * (binLen n + 2)) 0 = w) :
    a = expWire S n st 0 0 w 0 (fun _ ↦ 0) := by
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

private theorem evalLayer_step_20_25 {p : ℕ} {F : LayeredCircuitFam p}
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
    (w : ℕ) (hwB : w < 2 ^ (S.expFm * (binLen n + 2))) :
    let ℓ3 := S.maxFlatHeight + 2 + 4 * eF.1 + 3
    let eIdx : Fin (F.circ n).depth := ⟨eF.1, (F.hdepth n).symm ▸ eF.2⟩
    let prevF := (F.circ n).evalLayer x eF.1
    let orVal (hw : w < (F.circ n).width) := decide (∃ a : Fin (F.circ n).width,
      (F.circ n).edge eIdx a ⟨w, hw⟩ = true ∧ prevF a = true)
    let andVal (hw : w < (F.circ n).width) := decide (∀ a : Fin (F.circ n).width,
      (F.circ n).edge eIdx a ⟨w, hw⟩ = true → prevF a = true)
    let majVal (hw : w < (F.circ n).width) :=
      let inputs := (Finset.univ : Finset (Fin (F.circ n).width)).filter
        (fun a ↦ (F.circ n).edge eIdx a ⟨w, hw⟩ = true)
      let ones := inputs.filter (fun a ↦ prevF a = true)
      decide (inputs.card < 2 * ones.card)
    (∀ h20 : expWire S n 20 0 0 w 0 (fun _ ↦ 0) < ((S.foToDlogFam allowMaj).circ n).width,
      ((S.foToDlogFam allowMaj).circ n).evalLayer x ℓ3
          ⟨expWire S n 20 0 0 w 0 (fun _ ↦ 0), h20⟩ =
        if hw : w < (F.circ n).width then
          decide ((F.circ n).gateLayer eIdx ⟨w, hw⟩ = .or) && orVal hw
        else false) ∧
    (∀ h21 : expWire S n 21 0 0 w 0 (fun _ ↦ 0) < ((S.foToDlogFam allowMaj).circ n).width,
      ((S.foToDlogFam allowMaj).circ n).evalLayer x ℓ3
          ⟨expWire S n 21 0 0 w 0 (fun _ ↦ 0), h21⟩ =
        if hw : w < (F.circ n).width then
          decide ((F.circ n).gateLayer eIdx ⟨w, hw⟩ = .and) && andVal hw
        else false) ∧
    (∀ h22 : expWire S n 22 0 0 w 0 (fun _ ↦ 0) < ((S.foToDlogFam allowMaj).circ n).width,
      ((S.foToDlogFam allowMaj).circ n).evalLayer x ℓ3
          ⟨expWire S n 22 0 0 w 0 (fun _ ↦ 0), h22⟩ =
        if hw : w < (F.circ n).width then
          decide ((F.circ n).gateLayer eIdx ⟨w, hw⟩ = .or) && !(orVal hw)
        else false) ∧
    (∀ h23 : expWire S n 23 0 0 w 0 (fun _ ↦ 0) < ((S.foToDlogFam allowMaj).circ n).width,
      ((S.foToDlogFam allowMaj).circ n).evalLayer x ℓ3
          ⟨expWire S n 23 0 0 w 0 (fun _ ↦ 0), h23⟩ =
        if hw : w < (F.circ n).width then
          decide ((F.circ n).gateLayer eIdx ⟨w, hw⟩ = .and) && !(andVal hw)
        else false) ∧
    (allowMaj = true →
      (∀ h24 : expWire S n 24 0 0 w 0 (fun _ ↦ 0) < ((S.foToDlogFam allowMaj).circ n).width,
        ((S.foToDlogFam allowMaj).circ n).evalLayer x ℓ3
            ⟨expWire S n 24 0 0 w 0 (fun _ ↦ 0), h24⟩ =
          if hw : w < (F.circ n).width then
            decide ((F.circ n).gateLayer eIdx ⟨w, hw⟩ = .maj) && majVal hw
          else false) ∧
      (∀ h25 : expWire S n 25 0 0 w 0 (fun _ ↦ 0) < ((S.foToDlogFam allowMaj).circ n).width,
        ((S.foToDlogFam allowMaj).circ n).evalLayer x ℓ3
            ⟨expWire S n 25 0 0 w 0 (fun _ ↦ 0), h25⟩ =
          if hw : w < (F.circ n).width then
            decide ((F.circ n).gateLayer eIdx ⟨w, hw⟩ = .maj) && !(majVal hw)
          else false)) := by
  set H := S.maxFlatHeight
  set B := S.expFm * (binLen n + 2)
  set ℓ2 := H + 2 + 4 * eF.1 + 2
  set eIdx : Fin (F.circ n).depth := ⟨eF.1, (F.hdepth n).symm ▸ eF.2⟩
  have hℓ2_exp : ℓ2 < ((S.foToDlogFam allowMaj).circ n).depth := by
    dsimp [FOUniformSpec.foToDlogFam, FOUniformSpec.expDepth, ℓ2, H]; omega
  have hℓ2_not_lt : ¬(ℓ2 < H) := by dsimp [ℓ2]; omega
  have hℓ2_ne_H : ℓ2 ≠ H := by dsimp [ℓ2]; omega
  have hℓ2_ne_H1 : ℓ2 ≠ H + 1 := by dsimp [ℓ2]; omega
  have hℓ2_lt_tot : ℓ2 < H + 2 + 4 * F.depth := by dsimp [ℓ2]; omega
  have hstep2 : (ℓ2 - (H + 2)) % 4 = 2 := by dsimp [ℓ2]; omega
  dsimp only [H] at hℓ2_not_lt hℓ2_ne_H hℓ2_ne_H1 hℓ2_lt_tot hstep2
  have h0 : 0 < 2 ^ B := Nat.two_pow_pos _
  have hraw := rawFormula_eval_layer S hM n eF
  have step2_eval : ∀ (st fOff stPrev : ℕ) (targetKind : LayeredGateKind)
      (rhsVal : w < (F.circ n).width → Bool)
      (hst : st < 2 ^ B) (hstPrev : stPrev < 2 ^ B) (hfOff : fOff < 3)
      (hcases : (st = 20 ∧ fOff = 1 ∧ stPrev = 14 ∧ targetKind = .or) ∨
                (st = 21 ∧ fOff = 0 ∧ stPrev = 15 ∧ targetKind = .and) ∨
                (st = 22 ∧ fOff = 1 ∧ stPrev = 17 ∧ targetKind = .or) ∨
                (st = 23 ∧ fOff = 0 ∧ stPrev = 16 ∧ targetKind = .and) ∨
                (allowMaj = true ∧ st = 24 ∧ fOff = 2 ∧ stPrev = 18 ∧ targetKind = .maj) ∨
                (allowMaj = true ∧ st = 25 ∧ fOff = 2 ∧ stPrev = 19 ∧ targetKind = .maj))
      (hprev : ∀ (hw : w < (F.circ n).width)
        (hs : expWire S n stPrev 0 0 w 0 (fun _ ↦ 0) < ((S.foToDlogFam allowMaj).circ n).width),
        ((S.foToDlogFam allowMaj).circ n).evalLayer x ℓ2
            ⟨expWire S n stPrev 0 0 w 0 (fun _ ↦ 0), hs⟩ = rhsVal hw)
      (hw_wire : expWire S n st 0 0 w 0 (fun _ ↦ 0) < ((S.foToDlogFam allowMaj).circ n).width),
      ((S.foToDlogFam allowMaj).circ n).evalLayer x (ℓ2 + 1)
          ⟨expWire S n st 0 0 w 0 (fun _ ↦ 0), hw_wire⟩ =
        if hw : w < (F.circ n).width then
          decide ((F.circ n).gateLayer eIdx ⟨w, hw⟩ = targetKind) && rhsVal hw
        else false := by
    intro st fOff stPrev targetKind rhsVal hst hstPrev hfOff hcases hprev hw_wire
    have hw_pow := expWire_lt_pow S n hst h0 h0 hwB h0 (fun _ ↦ h0)
    have hst_ch := binChunk_expWire_stage S n hst h0 h0 hwB h0 (fun _ ↦ h0)
    have hc0 := binChunk_expWire_0 S n hst h0 h0 hwB h0 (fun _ ↦ h0)
    have hzs := zerosIco_expWire S n (lo := 1) hst h0 h0 hwB h0 (fun _ ↦ h0) le_rfl
      (fun _ _ ↦ by omega) (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    have hfId_lt : 5 + 5 * eF.1 + fOff < 5 + 5 * F.depth := by omega
    have hfId_B : 5 + 5 * eF.1 + fOff < 2 ^ B := S.const_lt_two_pow_chunkB n (by omega)
    let wF := expWire S n 0 (5 + 5 * eF.1 + fOff) 0 w 0 (fun _ ↦ 0)
    let wS := expWire S n stPrev 0 0 w 0 (fun _ ↦ 0)
    have hwF : wF < ((S.foToDlogFam allowMaj).circ n).width :=
      expWire_lt_width_of S n h0 hfId_B h0 hwB h0
    have hwS : wS < ((S.foToDlogFam allowMaj).circ n).width :=
      expWire_lt_width_of S n hstPrev h0 h0 hwB h0
    have hgate : ((S.foToDlogFam allowMaj).circ n).gateLayer ⟨ℓ2, hℓ2_exp⟩
        ⟨expWire S n st 0 0 w 0 (fun _ ↦ 0), hw_wire⟩ = .and := by
      dsimp only [FOUniformSpec.foToDlogFam, FOUniformSpec.expGateLayer]
      simp only [hw_pow, ↓reduceIte, hℓ2_not_lt, hℓ2_ne_H, hℓ2_ne_H1, hℓ2_lt_tot, hstep2,
        hst_ch, hzs]
      rcases hcases with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
        ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> simp
    have hedge_iff : ∀ a : Fin ((S.foToDlogFam allowMaj).circ n).width,
        ((S.foToDlogFam allowMaj).circ n).edge ⟨ℓ2, hℓ2_exp⟩ a
          ⟨expWire S n st 0 0 w 0 (fun _ ↦ 0), hw_wire⟩ = true ↔ a.1 = wF ∨ a.1 = wS := by
      intro a
      dsimp only [FOUniformSpec.foToDlogFam, FOUniformSpec.expEdge,
        FOUniformSpec.isPassthroughStage]
      simp only [hw_pow, and_true, hℓ2_not_lt, hℓ2_ne_H, hℓ2_ne_H1, hℓ2_lt_tot, ↓reduceIte,
        hstep2, hst_ch, hzs, hc0]
      by_cases ha_pow : a.1 < 2 ^ (S.slotCount * (S.expFm * (binLen n + 2)))
      · simp only [ha_pow, ↓reduceIte]
        have hst_ne0 : st ≠ 0 := by
          rcases hcases with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
            ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> omega
        have hst_ne3 : st ≠ 3 := by
          rcases hcases with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
            ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> omega
        simp only [hst_ne0, hst_ne3, false_and, and_false, decide_false, Bool.false_and,
          Bool.false_or]
        have hF_iff : (decide (binChunk a.1 B S.slotStage = 0 ∧
              binChunk a.1 B S.slotF = 5 + 5 * eF.1 + fOff ∧
              binChunk a.1 B S.slotSub = 0 ∧ binChunk a.1 B 1 = 0 ∧
              binChunk a.1 B 0 = w) && FOUniformSpec.zerosIco B 2 S.slotSub a.1) = true ↔
            a.1 = wF := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · rintro ⟨⟨hstA, hfA, hsA, ha1, ha0⟩, hza⟩
            exact wire_eq_expWire_of_chunks S n a.1 ha_pow hstA hfA hsA ha0 ha1 (fun j hj ↦
              zerosIco_elim hza (by omega) (by dsimp [FOUniformSpec.slotSub]; omega))
          · intro ha; rw [ha]
            exact ⟨⟨binChunk_expWire_stage S n h0 hfId_B h0 hwB h0 (fun _ ↦ h0),
              binChunk_expWire_f S n h0 hfId_B h0 hwB h0 (fun _ ↦ h0),
              binChunk_expWire_sub S n h0 hfId_B h0 hwB h0 (fun _ ↦ h0),
              binChunk_expWire_1 S n h0 hfId_B h0 hwB h0 (fun _ ↦ h0),
              binChunk_expWire_0 S n h0 hfId_B h0 hwB h0 (fun _ ↦ h0)⟩,
              zerosIco_expWire S n h0 hfId_B h0 hwB h0 (fun _ ↦ h0)
                (by dsimp [FOUniformSpec.slotStage, FOUniformSpec.slotSub]; omega)
                (fun _ _ ↦ by omega) (fun _ _ ↦ by omega) (fun _ _ _ _ ↦ rfl)
                (fun _ _ ↦ by omega)
                (fun _ _ ↦ by dsimp [FOUniformSpec.slotF, FOUniformSpec.slotSub] at *; omega)⟩
        have hS_iff : (decide (binChunk a.1 B S.slotStage = stPrev ∧ binChunk a.1 B 0 = w) &&
            FOUniformSpec.zerosIco B 1 S.slotStage a.1) = true ↔ a.1 = wS := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · rintro ⟨⟨hstA, ha0⟩, hza⟩
            exact wire_eq_expWire_stage_w0 S n a.1 stPrev w ha_pow hstA hza ha0
          · intro ha; rw [ha]
            exact ⟨⟨binChunk_expWire_stage S n hstPrev h0 h0 hwB h0 (fun _ ↦ h0),
              binChunk_expWire_0 S n hstPrev h0 h0 hwB h0 (fun _ ↦ h0)⟩,
              zerosIco_expWire S n hstPrev h0 h0 hwB h0 (fun _ ↦ h0) le_rfl
                (fun _ _ ↦ by omega) (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
                (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)⟩
        have he_div : (ℓ2 - (S.maxFlatHeight + 2)) / 4 = eF.1 := by dsimp [ℓ2, H]; omega
        dsimp only [B] at hF_iff hS_iff
        simp only [he_div]
        rcases hcases with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;>
          simpa using or_congr hF_iff hS_iff
      · simp only [ha_pow, ↓reduceIte, Bool.false_eq_true, false_iff]
        rintro (ha | ha) <;>
          [exact ha_pow (ha ▸ expWire_lt_pow S n h0 hfId_B h0 hwB h0 (fun _ ↦ h0));
          exact ha_pow (ha ▸ expWire_lt_pow S n hstPrev h0 h0 hwB h0 (fun _ ↦ h0))]
    have hevF : ((S.foToDlogFam allowMaj).circ n).evalLayer x ℓ2 ⟨wF, hwF⟩ =
        if hw : w < (F.circ n).width then
          decide ((F.circ n).gateLayer eIdx ⟨w, hw⟩ = targetKind)
        else false := by
      have hp := evalLayer_stage0_pass allowMaj S n x ⟨5 + 5 * eF.1 + fOff, hfId_lt⟩ hwB h0
        (2 + 4 * eF.1 + 2) (by omega) hwF
      rw [show S.maxFlatHeight + (2 + 4 * eF.1 + 2) = ℓ2 by dsimp [ℓ2, H]; omega] at hp
      have hp' : ((S.foToDlogFam allowMaj).circ n).evalLayer x ℓ2 ⟨wF, hwF⟩ =
          if S.isEdgeNeg ⟨5 + 5 * eF.1 + fOff, hfId_lt⟩ then
            !((S.rawFormula ⟨5 + 5 * eF.1 + fOff, hfId_lt⟩).eval n ![w, 0])
          else (S.rawFormula ⟨5 + 5 * eF.1 + fOff, hfId_lt⟩).eval n ![w, 0] := hp
      simp only [hp', isEdgeNeg_gateLayer S eF fOff hfOff, Bool.false_eq_true, ↓reduceIte]
      rcases hcases with ⟨_, rfl, _, rfl⟩ | ⟨_, rfl, _, rfl⟩ | ⟨_, rfl, _, rfl⟩ |
        ⟨_, rfl, _, rfl⟩ | ⟨_, _, rfl, _, rfl⟩ | ⟨_, _, rfl, _, rfl⟩ <;>
        (first | rw [hraw.2.1 w 0] | (simp only [Nat.add_zero]; rw [hraw.1 w 0]) |
          rw [hraw.2.2.1 w 0]) <;>
        (by_cases hw : w < (F.circ n).width
         · rw [dite_eq_left hw]
           simp only [decide_eq_decide, eIdx]
           exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨hw, trivial, h⟩⟩
         · rw [dite_eq_right hw]
           simp [hw])
    rw [evalLayer_succ_and _ x hℓ2_exp _ hgate]
    by_cases hw : w < (F.circ n).width
    · rw [dite_eq_left hw] at hevF ⊢
      have hevS := hprev hw hwS
      rw [← hevF, ← hevS]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, Bool.and_eq_true]
      constructor
      · intro hall
        exact ⟨hall ⟨wF, hwF⟩ ((hedge_iff ⟨wF, hwF⟩).mpr (Or.inl rfl)),
          hall ⟨wS, hwS⟩ ((hedge_iff ⟨wS, hwS⟩).mpr (Or.inr rfl))⟩
      · rintro ⟨hFv, hSv⟩ a ha
        rcases (hedge_iff a).mp ha with ha_eq | ha_eq
        · exact (Fin.ext ha_eq : a = ⟨wF, hwF⟩) ▸ hFv
        · exact (Fin.ext ha_eq : a = ⟨wS, hwS⟩) ▸ hSv
    · rw [dite_eq_right hw] at hevF ⊢
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, Bool.false_eq_true, iff_false, not_forall]
      exact ⟨⟨wF, hwF⟩, (hedge_iff ⟨wF, hwF⟩).mpr (Or.inl rfl), by simp [hevF]⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h20
    exact step2_eval 20 1 14 .or _ (S.const_lt_two_pow_chunkB n (by omega))
      (S.const_lt_two_pow_chunkB n (by omega)) (by omega) (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
      (fun hw hs ↦ (evalLayer_step_14_17 allowMaj S hM n x eF ih8 ih9 hw).1 hs) h20
  · intro h21
    exact step2_eval 21 0 15 .and _ (S.const_lt_two_pow_chunkB n (by omega))
      (S.const_lt_two_pow_chunkB n (by omega)) (by omega)
      (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))
      (fun hw hs ↦ (evalLayer_step_14_17 allowMaj S hM n x eF ih8 ih9 hw).2.1 hs) h21
  · intro h22
    exact step2_eval 22 1 17 .or _ (S.const_lt_two_pow_chunkB n (by omega))
      (S.const_lt_two_pow_chunkB n (by omega)) (by omega)
      (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))
      (fun hw hs ↦ (evalLayer_step_14_17 allowMaj S hM n x eF ih8 ih9 hw).2.2.2 hs) h22
  · intro h23
    exact step2_eval 23 0 16 .and _ (S.const_lt_two_pow_chunkB n (by omega))
      (S.const_lt_two_pow_chunkB n (by omega)) (by omega)
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))))
      (fun hw hs ↦ (evalLayer_step_14_17 allowMaj S hM n x eF ih8 ih9 hw).2.2.1 hs) h23
  · intro hmaj
    subst hmaj
    refine ⟨?_, ?_⟩
    · intro h24
      exact step2_eval 24 2 18 .maj _ (S.const_lt_two_pow_chunkB n (by omega))
        (S.const_lt_two_pow_chunkB n (by omega)) (by omega)
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)))))
        (fun hw hs ↦ (evalLayer_step_18_19 S hM n x eF ih8 ih9 hw).1 hs) h24
    · intro h25
      exact step2_eval 25 2 19 .maj _ (S.const_lt_two_pow_chunkB n (by omega))
        (S.const_lt_two_pow_chunkB n (by omega)) (by omega)
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩)))))
        (fun hw hs ↦ (evalLayer_step_18_19 S hM n x eF ih8 ih9 hw).2 hs) h25

private theorem evalLayer_step_8_9 {p : ℕ} {F : LayeredCircuitFam p}
    (allowMaj : Bool) (S : FOUniformSpec p F.depth F.deg) (hM : S.Matches F)
    (hallow : allowMaj = true ∨ F.IsPureAC)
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
          if hu : u < (F.circ n).width then !((F.circ n).evalLayer x eF.1 ⟨u, hu⟩) else false) :
    ∀ w < 2 ^ (S.expFm * (binLen n + 2)),
      (∀ hw8 : expWire S n 8 0 0 w 0 (fun _ ↦ 0) < ((S.foToDlogFam allowMaj).circ n).width,
        ((S.foToDlogFam allowMaj).circ n).evalLayer x (S.maxFlatHeight + 2 + 4 * (eF.1 + 1))
            ⟨expWire S n 8 0 0 w 0 (fun _ ↦ 0), hw8⟩ =
          if hw : w < (F.circ n).width then (F.circ n).evalLayer x (eF.1 + 1) ⟨w, hw⟩ else false) ∧
      (∀ hw9 : expWire S n 9 0 0 w 0 (fun _ ↦ 0) < ((S.foToDlogFam allowMaj).circ n).width,
        ((S.foToDlogFam allowMaj).circ n).evalLayer x (S.maxFlatHeight + 2 + 4 * (eF.1 + 1))
            ⟨expWire S n 9 0 0 w 0 (fun _ ↦ 0), hw9⟩ =
          if hw : w < (F.circ n).width then !((F.circ n).evalLayer x (eF.1 + 1) ⟨w, hw⟩)
          else false) := by
  intro w hwB
  set H := S.maxFlatHeight
  set B := S.expFm * (binLen n + 2)
  set ℓ3 := H + 2 + 4 * eF.1 + 3
  have hℓ_eq : H + 2 + 4 * (eF.1 + 1) = ℓ3 + 1 := by dsimp [ℓ3]; omega
  rw [hℓ_eq]
  have hℓ3_exp : ℓ3 < ((S.foToDlogFam allowMaj).circ n).depth := by
    dsimp [FOUniformSpec.foToDlogFam, FOUniformSpec.expDepth, ℓ3, H]; omega
  have hℓ3_not_lt : ¬(ℓ3 < H) := by dsimp [ℓ3]; omega
  have hℓ3_ne_H : ℓ3 ≠ H := by dsimp [ℓ3]; omega
  have hℓ3_ne_H1 : ℓ3 ≠ H + 1 := by dsimp [ℓ3]; omega
  have hℓ3_lt_tot : ℓ3 < H + 2 + 4 * F.depth := by dsimp [ℓ3]; omega
  have hstep3 : (ℓ3 - (H + 2)) % 4 = 3 := by dsimp [ℓ3]; omega
  dsimp only [H] at hℓ3_not_lt hℓ3_ne_H hℓ3_ne_H1 hℓ3_lt_tot hstep3
  have h0 : 0 < 2 ^ B := Nat.two_pow_pos _
  have h8B : 8 < 2 ^ B := S.const_lt_two_pow_chunkB n (by omega)
  have h9B : 9 < 2 ^ B := S.const_lt_two_pow_chunkB n (by omega)
  have h20B : 20 < 2 ^ B := S.const_lt_two_pow_chunkB n (by omega)
  have h21B : 21 < 2 ^ B := S.const_lt_two_pow_chunkB n (by omega)
  have h22B : 22 < 2 ^ B := S.const_lt_two_pow_chunkB n (by omega)
  have h23B : 23 < 2 ^ B := S.const_lt_two_pow_chunkB n (by omega)
  have h24B : 24 < 2 ^ B := S.const_lt_two_pow_chunkB n (by omega)
  have h25B : 25 < 2 ^ B := S.const_lt_two_pow_chunkB n (by omega)
  have hs20 := evalLayer_step_20_25 allowMaj S hM n x eF ih8 ih9 w hwB
  have eval_out_stage : ∀ (stOut stA stB stC : ℕ)
      (hstOut : stOut < 2 ^ B) (hstA : stA < 2 ^ B) (hstB : stB < 2 ^ B) (hstC : stC < 2 ^ B)
      (hpair : (stOut = 8 ∧ stA = 20 ∧ stB = 21 ∧ stC = 24) ∨
               (stOut = 9 ∧ stA = 22 ∧ stB = 23 ∧ stC = 25))
      (hw : expWire S n stOut 0 0 w 0 (fun _ ↦ 0) < ((S.foToDlogFam allowMaj).circ n).width),
      ((S.foToDlogFam allowMaj).circ n).evalLayer x (ℓ3 + 1)
          ⟨expWire S n stOut 0 0 w 0 (fun _ ↦ 0), hw⟩ =
        if hw' : w < (F.circ n).width then
          (if stOut = 8 then (F.circ n).evalLayer x (eF.1 + 1) ⟨w, hw'⟩
           else !((F.circ n).evalLayer x (eF.1 + 1) ⟨w, hw'⟩))
        else false := by
    intro stOut stA stB stC hstOut hstA hstB hstC hpair hw
    have hw_pow := expWire_lt_pow S n hstOut h0 h0 hwB h0 (fun _ ↦ h0)
    have hst_ch := binChunk_expWire_stage S n hstOut h0 h0 hwB h0 (fun _ ↦ h0)
    have hc0 := binChunk_expWire_0 S n hstOut h0 h0 hwB h0 (fun _ ↦ h0)
    have hzs := zerosIco_expWire S n (lo := 1) hstOut h0 h0 hwB h0 (fun _ ↦ h0) le_rfl
      (fun _ _ ↦ by omega) (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    have hgate : ((S.foToDlogFam allowMaj).circ n).gateLayer ⟨ℓ3, hℓ3_exp⟩
        ⟨expWire S n stOut 0 0 w 0 (fun _ ↦ 0), hw⟩ = .or := by
      dsimp only [FOUniformSpec.foToDlogFam, FOUniformSpec.expGateLayer]
      simp only [hw_pow, ↓reduceIte, hℓ3_not_lt, hℓ3_ne_H, hℓ3_ne_H1, hℓ3_lt_tot, hstep3]
      simp
    let wA := expWire S n stA 0 0 w 0 (fun _ ↦ 0)
    let wB := expWire S n stB 0 0 w 0 (fun _ ↦ 0)
    let wC := expWire S n stC 0 0 w 0 (fun _ ↦ 0)
    have hwA : wA < ((S.foToDlogFam allowMaj).circ n).width :=
      expWire_lt_width_of S n hstA h0 h0 hwB h0
    have hwB' : wB < ((S.foToDlogFam allowMaj).circ n).width :=
      expWire_lt_width_of S n hstB h0 h0 hwB h0
    have hwC : wC < ((S.foToDlogFam allowMaj).circ n).width :=
      expWire_lt_width_of S n hstC h0 h0 hwB h0
    have hedge_iff : ∀ a : Fin ((S.foToDlogFam allowMaj).circ n).width,
        ((S.foToDlogFam allowMaj).circ n).edge ⟨ℓ3, hℓ3_exp⟩ a
          ⟨expWire S n stOut 0 0 w 0 (fun _ ↦ 0), hw⟩ = true ↔
          a.1 = wA ∨ a.1 = wB ∨ (allowMaj = true ∧ a.1 = wC) := by
      intro a
      have hlhs : ((S.foToDlogFam allowMaj).circ n).edge ⟨ℓ3, hℓ3_exp⟩ a
          ⟨expWire S n stOut 0 0 w 0 (fun _ ↦ 0), hw⟩ = true ↔
          (a.1 < 2 ^ (S.slotCount * (S.expFm * (binLen n + 2))) ∧
            if stOut = 8 then
              ((binChunk a.1 (S.expFm * (binLen n + 2)) S.slotStage = 20 ∨
                binChunk a.1 (S.expFm * (binLen n + 2)) S.slotStage = 21 ∨
                (allowMaj = true ∧
                  binChunk a.1 (S.expFm * (binLen n + 2)) S.slotStage = 24)) ∧
                binChunk a.1 (S.expFm * (binLen n + 2)) 0 = w) ∧
              FOUniformSpec.zerosIco (S.expFm * (binLen n + 2)) 1 S.slotStage a.1 = true
            else
              ((binChunk a.1 (S.expFm * (binLen n + 2)) S.slotStage = 22 ∨
                binChunk a.1 (S.expFm * (binLen n + 2)) S.slotStage = 23 ∨
                (allowMaj = true ∧
                  binChunk a.1 (S.expFm * (binLen n + 2)) S.slotStage = 25)) ∧
                binChunk a.1 (S.expFm * (binLen n + 2)) 0 = w) ∧
              FOUniformSpec.zerosIco (S.expFm * (binLen n + 2)) 1 S.slotStage a.1 = true) := by
        dsimp only [FOUniformSpec.foToDlogFam, FOUniformSpec.expEdge,
          FOUniformSpec.isPassthroughStage]
        simp only [hw_pow, and_true, hℓ3_not_lt, hℓ3_ne_H, hℓ3_ne_H1, hℓ3_lt_tot, ↓reduceIte,
          hstep3, hst_ch, hzs, hc0]
        by_cases ha_pow : a.1 < 2 ^ (S.slotCount * (S.expFm * (binLen n + 2)))
        · rcases hpair with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> simp [ha_pow]
        · rcases hpair with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> simp [ha_pow]
      rw [hlhs]
      by_cases ha_pow : a.1 < 2 ^ (S.slotCount * (S.expFm * (binLen n + 2)))
      · simp only [ha_pow, true_and]
        have mk_iff : ∀ stP (hstP : stP < 2 ^ B),
            (binChunk a.1 (S.expFm * (binLen n + 2)) S.slotStage = stP ∧
              binChunk a.1 (S.expFm * (binLen n + 2)) 0 = w) ∧
              FOUniformSpec.zerosIco (S.expFm * (binLen n + 2)) 1 S.slotStage a.1 = true ↔
              a.1 = expWire S n stP 0 0 w 0 (fun _ ↦ 0) := by
          intro stP hstP
          constructor
          · rintro ⟨⟨hstA', ha0⟩, hza⟩
            exact wire_eq_expWire_stage_w0 S n a.1 stP w ha_pow hstA' hza ha0
          · intro ha; rw [ha]
            exact ⟨⟨binChunk_expWire_stage S n hstP h0 h0 hwB h0 (fun _ ↦ h0),
              binChunk_expWire_0 S n hstP h0 h0 hwB h0 (fun _ ↦ h0)⟩,
              zerosIco_expWire S n hstP h0 h0 hwB h0 (fun _ ↦ h0) le_rfl (fun _ _ ↦ by omega)
                (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)⟩
        rcases hpair with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
        · simp only [↓reduceIte]
          constructor
          · rintro ⟨⟨h20 | h21 | ⟨hm, h24⟩, ha0⟩, hza⟩
            · exact Or.inl ((mk_iff 20 hstA).mp ⟨⟨h20, ha0⟩, hza⟩)
            · exact Or.inr (Or.inl ((mk_iff 21 hstB).mp ⟨⟨h21, ha0⟩, hza⟩))
            · exact Or.inr (Or.inr ⟨hm, (mk_iff 24 hstC).mp ⟨⟨h24, ha0⟩, hza⟩⟩)
          · rintro (ha | ha | ⟨hm, ha⟩)
            · have t := (mk_iff 20 hstA).mpr ha; exact ⟨⟨Or.inl t.1.1, t.1.2⟩, t.2⟩
            · have t := (mk_iff 21 hstB).mpr ha; exact ⟨⟨Or.inr (Or.inl t.1.1), t.1.2⟩, t.2⟩
            · have t := (mk_iff 24 hstC).mpr ha; exact ⟨⟨Or.inr (Or.inr ⟨hm, t.1.1⟩), t.1.2⟩, t.2⟩
        · simp only [show (9 : ℕ) ≠ 8 by omega, ↓reduceIte]
          constructor
          · rintro ⟨⟨h22 | h23 | ⟨hm, h25⟩, ha0⟩, hza⟩
            · exact Or.inl ((mk_iff 22 hstA).mp ⟨⟨h22, ha0⟩, hza⟩)
            · exact Or.inr (Or.inl ((mk_iff 23 hstB).mp ⟨⟨h23, ha0⟩, hza⟩))
            · exact Or.inr (Or.inr ⟨hm, (mk_iff 25 hstC).mp ⟨⟨h25, ha0⟩, hza⟩⟩)
          · rintro (ha | ha | ⟨hm, ha⟩)
            · have t := (mk_iff 22 hstA).mpr ha; exact ⟨⟨Or.inl t.1.1, t.1.2⟩, t.2⟩
            · have t := (mk_iff 23 hstB).mpr ha; exact ⟨⟨Or.inr (Or.inl t.1.1), t.1.2⟩, t.2⟩
            · have t := (mk_iff 25 hstC).mpr ha; exact ⟨⟨Or.inr (Or.inr ⟨hm, t.1.1⟩), t.1.2⟩, t.2⟩
      · simp only [ha_pow, false_and, false_iff]
        rintro (ha | ha | ⟨_, ha⟩)
        · exact ha_pow (ha ▸ expWire_lt_pow S n hstA h0 h0 hwB h0 (fun _ ↦ h0))
        · exact ha_pow (ha ▸ expWire_lt_pow S n hstB h0 h0 hwB h0 (fun _ ↦ h0))
        · exact ha_pow (ha ▸ expWire_lt_pow S n hstC h0 h0 hwB h0 (fun _ ↦ h0))
    rw [evalLayer_succ_or _ x hℓ3_exp _ hgate]
    by_cases hw' : w < (F.circ n).width
    · simp only [hw', ↓reduceDIte]
      set eIdx : Fin (F.circ n).depth := ⟨eF.1, (F.hdepth n).symm ▸ eF.2⟩
      have he_lt : eF.1 < (F.circ n).depth := (F.hdepth n).symm ▸ eF.2
      have hev_eq :
          (((S.foToDlogFam allowMaj).circ n).evalLayer x ℓ3 ⟨wA, hwA⟩ = true ∨
           ((S.foToDlogFam allowMaj).circ n).evalLayer x ℓ3 ⟨wB, hwB'⟩ = true ∨
           (allowMaj = true ∧ ((S.foToDlogFam allowMaj).circ n).evalLayer x ℓ3 ⟨wC, hwC⟩ = true)) ↔
          (if stOut = 8 then (F.circ n).evalLayer x (eF.1 + 1) ⟨w, hw'⟩
           else !((F.circ n).evalLayer x (eF.1 + 1) ⟨w, hw'⟩)) = true := by
        rcases hpair with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
        · rw [hs20.1 hwA, hs20.2.1 hwB']
          simp only [hw', ↓reduceDIte, he_lt, LayeredCircuit.evalLayer, Bool.and_eq_true,
            decide_eq_true_eq]
          cases hgk : (F.circ n).gateLayer ⟨eF.1, he_lt⟩ ⟨w, hw'⟩ with
          | input | not | const =>
            exact absurd ((F.circ n).hgateLayer eIdx ⟨w, hw'⟩) (by simp [hgk, eIdx])
          | and | or =>
            by_cases hm : allowMaj = true
            · subst hm; rw [(hs20.2.2.2.2 rfl).1 hwC]; simp [hw', hgk, eIdx]
            · simp [hm, eIdx]
          | maj =>
            rcases hallow with rfl | hAC
            · rw [(hs20.2.2.2.2 rfl).1 hwC]; simp [hw', hgk, eIdx]
            · exact absurd hgk (hAC n eIdx ⟨w, hw'⟩)
        · rw [hs20.2.2.1 hwA, hs20.2.2.2.1 hwB']
          simp only [hw', ↓reduceDIte, he_lt, LayeredCircuit.evalLayer, Bool.and_eq_true,
            decide_eq_true_eq]
          cases hgk : (F.circ n).gateLayer ⟨eF.1, he_lt⟩ ⟨w, hw'⟩ with
          | input | not | const =>
            exact absurd ((F.circ n).hgateLayer eIdx ⟨w, hw'⟩) (by simp [hgk, eIdx])
          | and | or =>
            by_cases hm : allowMaj = true
            · subst hm; rw [(hs20.2.2.2.2 rfl).2 hwC]; simp [hw', hgk, eIdx]
            · simp [hm, eIdx]
          | maj =>
            rcases hallow with rfl | hAC
            · rw [(hs20.2.2.2.2 rfl).2 hwC]; simp [hw', hgk, eIdx]
            · exact absurd hgk (hAC n eIdx ⟨w, hw'⟩)
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq, ← hev_eq]
      constructor
      · rintro ⟨a, ha, hav⟩
        rcases (hedge_iff a).mp ha with ha_eq | ha_eq | ⟨hm, ha_eq⟩
        · exact Or.inl ((Fin.ext ha_eq : a = ⟨wA, hwA⟩) ▸ hav)
        · exact Or.inr (Or.inl ((Fin.ext ha_eq : a = ⟨wB, hwB'⟩) ▸ hav))
        · exact Or.inr (Or.inr ⟨hm, (Fin.ext ha_eq : a = ⟨wC, hwC⟩) ▸ hav⟩)
      · rintro (hA | hB | ⟨hm, hC⟩)
        · exact ⟨⟨wA, hwA⟩, (hedge_iff ⟨wA, hwA⟩).mpr (Or.inl rfl), hA⟩
        · exact ⟨⟨wB, hwB'⟩, (hedge_iff ⟨wB, hwB'⟩).mpr (Or.inr (Or.inl rfl)), hB⟩
        · exact ⟨⟨wC, hwC⟩, (hedge_iff ⟨wC, hwC⟩).mpr (Or.inr (Or.inr ⟨hm, rfl⟩)), hC⟩
    · simp only [hw', ↓reduceDIte]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, Bool.false_eq_true, iff_false]
      rintro ⟨a, ha, hav⟩
      rcases (hedge_iff a).mp ha with ha_eq | ha_eq | ⟨hm, ha_eq⟩
      · rcases hpair with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
        · rw [(Fin.ext ha_eq : a = ⟨wA, hwA⟩), hs20.1 hwA] at hav; simp [hw'] at hav
        · rw [(Fin.ext ha_eq : a = ⟨wA, hwA⟩), hs20.2.2.1 hwA] at hav; simp [hw'] at hav
      · rcases hpair with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
        · rw [(Fin.ext ha_eq : a = ⟨wB, hwB'⟩), hs20.2.1 hwB'] at hav; simp [hw'] at hav
        · rw [(Fin.ext ha_eq : a = ⟨wB, hwB'⟩), hs20.2.2.2.1 hwB'] at hav; simp [hw'] at hav
      · rcases hpair with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
        · rw [(Fin.ext ha_eq : a = ⟨wC, hwC⟩), (hs20.2.2.2.2 hm).1 hwC] at hav; simp [hw'] at hav
        · rw [(Fin.ext ha_eq : a = ⟨wC, hwC⟩), (hs20.2.2.2.2 hm).2 hwC] at hav; simp [hw'] at hav
  refine ⟨fun hw8 ↦ ?_, fun hw9 ↦ ?_⟩
  · simpa using eval_out_stage 8 20 21 24 h8B h20B h21B h24B (Or.inl ⟨rfl, rfl, rfl, rfl⟩) hw8
  · simpa using eval_out_stage 9 22 23 25 h9B h22B h23B h25B
      (Or.inr ⟨rfl, rfl, rfl, rfl⟩) hw9

private theorem evalLayer_F_induction {p : ℕ} {F : LayeredCircuitFam p}
    (allowMaj : Bool) (S : FOUniformSpec p F.depth F.deg) (hM : S.Matches F)
    (hallow : allowMaj = true ∨ F.IsPureAC)
    (n : ℕ) (x : Fin (p * n) → Bool) :
    ∀ k (_hk : k ≤ F.depth), ∀ w < 2 ^ (S.expFm * (binLen n + 2)),
      (∀ hw8 : expWire S n 8 0 0 w 0 (fun _ ↦ 0) < ((S.foToDlogFam allowMaj).circ n).width,
        ((S.foToDlogFam allowMaj).circ n).evalLayer x (S.maxFlatHeight + 2 + 4 * k)
            ⟨expWire S n 8 0 0 w 0 (fun _ ↦ 0), hw8⟩ =
          if hw : w < (F.circ n).width then (F.circ n).evalLayer x k ⟨w, hw⟩ else false) ∧
      (∀ hw9 : expWire S n 9 0 0 w 0 (fun _ ↦ 0) < ((S.foToDlogFam allowMaj).circ n).width,
        ((S.foToDlogFam allowMaj).circ n).evalLayer x (S.maxFlatHeight + 2 + 4 * k)
            ⟨expWire S n 9 0 0 w 0 (fun _ ↦ 0), hw9⟩ =
          if hw : w < (F.circ n).width then !((F.circ n).evalLayer x k ⟨w, hw⟩) else false)
  | 0, _, w, hw => by
    simpa using evalLayer_layer0_F allowMaj S hM n x w hw
  | k + 1, hk, w, hw => by
    have ih := evalLayer_F_induction allowMaj S hM hallow n x k (Nat.le_of_succ_le hk)
    exact evalLayer_step_8_9 allowMaj S hM hallow n x ⟨k, hk⟩
      (fun u hu ↦ (ih u hu).1) (fun u hu ↦ (ih u hu).2) w hw

/-- **Correctness of `foToDlogFam`**: whenever `S` matches `F`, `F.Computes f`, and either
`allowMaj = true` or `F.IsPureAC`, the expanded circuit family `S.foToDlogFam allowMaj` computes
the same function `f`. -/
theorem foToDlogFam_computes {p : ℕ} {F : LayeredCircuitFam p}
    (allowMaj : Bool) (S : FOUniformSpec p F.depth F.deg) (hM : S.Matches F)
    {f : (Fin p → ℕ) → ℕ} (hcomp : F.Computes f) (hallow : allowMaj = true ∨ F.IsPureAC) :
    (S.foToDlogFam allowMaj).Computes f := by
  intro n v hlen
  rw [← hcomp n v hlen]
  set x := encodeArgs n v
  set H := S.maxFlatHeight
  set B := S.expFm * (binLen n + 2)
  have h0 : 0 < 2 ^ B := Nat.two_pow_pos _
  have h8B : 8 < 2 ^ B := S.const_lt_two_pow_chunkB n (by omega)
  have hout_lt_B : ((S.foToDlogFam allowMaj).circ n).outWidth ≤ 2 ^ B := by
    dsimp only [FOUniformSpec.foToDlogFam]
    apply Nat.pow_le_pow_right (by decide)
    have h1 := S.two_baseD0_le_compKDeg
    have h2 := S.compKDeg_mul_le_expFm
    exact Nat.mul_le_mul_right _ (by omega)
  have hCF_out_lt : (F.circ n).outWidth < ((S.foToDlogFam allowMaj).circ n).outWidth := by
    calc (F.circ n).outWidth ≤ (F.circ n).width := (F.circ n).hout_le
      _ = (n + 2) ^ F.deg := F.hwidth n
      _ < 2 ^ (FOUniformSpec.baseD0 p F.deg * (binLen n + 2)) :=
          FOUniformSpec.pow_deg_lt_two_pow_baseD0 p F.deg n
      _ = ((S.foToDlogFam allowMaj).circ n).outWidth := rfl
  have hbit : ∀ t < ((S.foToDlogFam allowMaj).circ n).outWidth,
      ((S.foToDlogFam allowMaj).circ n).evalOutBit x t = (F.circ n).evalOutBit x t := by
    intro t ht
    have ht_B : t < 2 ^ B := lt_of_lt_of_le ht hout_lt_B
    have ht_w : t < ((S.foToDlogFam allowMaj).circ n).width :=
      lt_of_lt_of_le ht ((S.foToDlogFam allowMaj).circ n).hout_le
    have ht_exp : t = expWire S n 0 0 0 t 0 (fun _ ↦ 0) :=
      (expWire_eq_zero_of_all_zero S n t ht_B).symm
    have hdep_eq : ((S.foToDlogFam allowMaj).circ n).depth = (H + 2 + 4 * F.depth) + 1 := by
      dsimp [FOUniformSpec.foToDlogFam, FOUniformSpec.expDepth, H]
    have hℓ_exp : H + 2 + 4 * F.depth < ((S.foToDlogFam allowMaj).circ n).depth := by
      rw [hdep_eq]; omega
    have hℓ_not_lt : ¬(H + 2 + 4 * F.depth < H) := by omega
    have hℓ_ne_H : H + 2 + 4 * F.depth ≠ H := by omega
    have hℓ_ne_H1 : H + 2 + 4 * F.depth ≠ H + 1 := by omega
    have hℓ_not_tot : ¬(H + 2 + 4 * F.depth < H + 2 + 4 * F.depth) := lt_irrefl _
    have ht_pow : t < 2 ^ (S.slotCount * B) := by
      rw [ht_exp]; exact expWire_lt_pow S n h0 h0 h0 ht_B h0 (fun _ ↦ h0)
    have hst_t : binChunk t B S.slotStage = 0 := by
      rw [ht_exp]; exact binChunk_expWire_stage S n h0 h0 h0 ht_B h0 (fun _ ↦ h0)
    have hf_t : binChunk t B S.slotF = 0 := by
      rw [ht_exp]; exact binChunk_expWire_f S n h0 h0 h0 ht_B h0 (fun _ ↦ h0)
    have hs_t : binChunk t B S.slotSub = 0 := by
      rw [ht_exp]; exact binChunk_expWire_sub S n h0 h0 h0 ht_B h0 (fun _ ↦ h0)
    have hc0_t : binChunk t B 0 = t := by
      conv_lhs => rw [ht_exp]
      exact binChunk_expWire_0 S n h0 h0 h0 ht_B h0 (fun _ ↦ h0)
    have hzs1 : FOUniformSpec.zerosIco B 1 S.slotSub t = true := by
      rw [ht_exp]
      exact zerosIco_expWire S n h0 h0 h0 ht_B h0 (fun _ ↦ h0)
        (by dsimp [FOUniformSpec.slotStage, FOUniformSpec.slotSub]; omega)
        (fun _ _ ↦ by omega) (fun _ _ ↦ by omega) (fun _ _ _ _ ↦ rfl)
        (fun _ _ ↦ by omega) (fun _ _ ↦ by omega)
    dsimp only [H, B] at hℓ_not_lt hℓ_ne_H hℓ_ne_H1 hℓ_not_tot ht_pow hst_t hf_t hs_t hc0_t hzs1
    have hgate : ((S.foToDlogFam allowMaj).circ n).gateLayer
        ⟨H + 2 + 4 * F.depth, hℓ_exp⟩ ⟨t, ht_w⟩ = .and := by
      dsimp only [FOUniformSpec.foToDlogFam, FOUniformSpec.expGateLayer, H]
      simp only [ht_pow, ↓reduceIte, hℓ_not_lt, hℓ_ne_H, hℓ_ne_H1, hℓ_not_tot, hst_t, hf_t, hs_t,
        hzs1]
      simp
    let w8 := expWire S n 8 0 0 t 0 (fun _ ↦ 0)
    let w0 := expWire S n 0 0 0 t 0 (fun _ ↦ 0)
    have hw8 : w8 < ((S.foToDlogFam allowMaj).circ n).width :=
      expWire_lt_width_of S n h8B h0 h0 ht_B h0
    have hw0 : w0 < ((S.foToDlogFam allowMaj).circ n).width :=
      expWire_lt_width_of S n h0 h0 h0 ht_B h0
    have hedge_iff : ∀ a : Fin ((S.foToDlogFam allowMaj).circ n).width,
        ((S.foToDlogFam allowMaj).circ n).edge ⟨H + 2 + 4 * F.depth, hℓ_exp⟩ a ⟨t, ht_w⟩ = true ↔
          a.1 = w8 ∨ a.1 = w0 := by
      intro a
      dsimp only [FOUniformSpec.foToDlogFam, FOUniformSpec.expEdge, H]
      simp only [ht_pow, and_true, hℓ_not_lt, hℓ_ne_H, hℓ_ne_H1, hℓ_not_tot, ↓reduceIte,
        hst_t, hf_t, hs_t, hzs1, hc0_t]
      by_cases ha_pow : a.1 < 2 ^ (S.slotCount * (S.expFm * (binLen n + 2)))
      · simp only [ha_pow, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
        have h8_iff : (binChunk a.1 B S.slotStage = 8 ∧
              FOUniformSpec.zerosIco B 1 S.slotStage a.1 = true) ∧
              binChunk a.1 B 0 = t ↔ a.1 = w8 := by
          constructor
          · rintro ⟨⟨hstA, hza⟩, ha0⟩
            exact wire_eq_expWire_stage_w0 S n a.1 8 t ha_pow hstA hza ha0
          · intro ha; rw [ha]
            exact ⟨⟨binChunk_expWire_stage S n h8B h0 h0 ht_B h0 (fun _ ↦ h0),
              zerosIco_expWire S n h8B h0 h0 ht_B h0 (fun _ ↦ h0) le_rfl
                (fun _ _ ↦ by omega) (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
                (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)⟩,
              binChunk_expWire_0 S n h8B h0 h0 ht_B h0 (fun _ ↦ h0)⟩
        have h0_iff : ((binChunk a.1 B S.slotStage = 0 ∧ binChunk a.1 B S.slotF = 0 ∧
              binChunk a.1 B S.slotSub = 0 ∧ binChunk a.1 B 1 = 0) ∧
              FOUniformSpec.zerosIco B 2 S.slotSub a.1 = true) ∧
              binChunk a.1 B 0 = t ↔ a.1 = w0 := by
          constructor
          · rintro ⟨⟨⟨hstA, hfA, hsA, ha1⟩, hza⟩, ha0⟩
            exact wire_eq_expWire_of_chunks S n a.1 ha_pow hstA hfA hsA ha0 ha1 (fun j hj ↦
              zerosIco_elim hza (by omega) (by dsimp [FOUniformSpec.slotSub]; omega))
          · intro ha; rw [ha]
            exact ⟨⟨⟨binChunk_expWire_stage S n h0 h0 h0 ht_B h0 (fun _ ↦ h0),
              binChunk_expWire_f S n h0 h0 h0 ht_B h0 (fun _ ↦ h0),
              binChunk_expWire_sub S n h0 h0 h0 ht_B h0 (fun _ ↦ h0),
              binChunk_expWire_1 S n h0 h0 h0 ht_B h0 (fun _ ↦ h0)⟩,
              zerosIco_expWire S n h0 h0 h0 ht_B h0 (fun _ ↦ h0)
                (by dsimp [FOUniformSpec.slotStage, FOUniformSpec.slotSub]; omega)
                (fun _ _ ↦ by omega) (fun _ _ ↦ by omega) (fun _ _ _ _ ↦ rfl)
                (fun _ _ ↦ by omega) (fun _ _ ↦ by omega)⟩,
              binChunk_expWire_0 S n h0 h0 h0 ht_B h0 (fun _ ↦ h0)⟩
        constructor
        · rintro ⟨h8 | h0', hc0_a⟩
          · exact Or.inl (h8_iff.mp ⟨h8, hc0_a⟩)
          · exact Or.inr (h0_iff.mp ⟨h0', hc0_a⟩)
        · rintro (ha | ha)
          · have := h8_iff.mpr ha; exact ⟨Or.inl this.1, this.2⟩
          · have := h0_iff.mpr ha; exact ⟨Or.inr this.1, this.2⟩
      · simp only [ha_pow, ↓reduceIte, Bool.false_eq_true, false_iff]
        rintro (ha | ha)
        · exact ha_pow (ha ▸ expWire_lt_pow S n h8B h0 h0 ht_B h0 (fun _ ↦ h0))
        · exact ha_pow (ha ▸ expWire_lt_pow S n h0 h0 h0 ht_B h0 (fun _ ↦ h0))
    have hev8 := (evalLayer_F_induction allowMaj S hM hallow n x F.depth le_rfl t ht_B).1 hw8
    have hev0 : ((S.foToDlogFam allowMaj).circ n).evalLayer x (H + 2 + 4 * F.depth) ⟨w0, hw0⟩ =
        decide (t < (F.circ n).width ∧ t < (F.circ n).outWidth) := by
      have hp := evalLayer_stage0_pass allowMaj S n x ⟨0, by omega⟩ ht_B h0
        (2 + 4 * F.depth) le_rfl hw0
      rw [show S.maxFlatHeight + (2 + 4 * F.depth) = H + 2 + 4 * F.depth by
        dsimp [H]; omega] at hp
      have hp' : ((S.foToDlogFam allowMaj).circ n).evalLayer x (H + 2 + 4 * F.depth) ⟨w0, hw0⟩ =
          if S.isEdgeNeg ⟨0, by omega⟩ then
            !((S.rawFormula ⟨0, by omega⟩).eval n ![t, 0])
          else (S.rawFormula ⟨0, by omega⟩).eval n ![t, 0] := hp
      have hneg0 : S.isEdgeNeg ⟨0, by omega⟩ = false := rfl
      simp only [hp', hneg0, Bool.false_eq_true, ↓reduceIte, (rawFormula_eval_spec S hM n).1 t 0,
        and_true]
    dsimp only [LayeredCircuit.evalOutBit, LayeredCircuit.evalNat]
    simp only [ht, ↓reduceDIte]
    rw [hdep_eq]
    dsimp only [LayeredCircuit.evalLayer]
    simp only [hℓ_exp, ↓reduceDIte, hgate]
    by_cases htout : t < (F.circ n).outWidth
    · have htw : t < (F.circ n).width := lt_of_lt_of_le htout (F.circ n).hout_le
      simp only [htout, ↓reduceDIte]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      constructor
      · intro hall
        have hres := hall ⟨w8, hw8⟩ ((hedge_iff ⟨w8, hw8⟩).mpr (Or.inl rfl))
        rw [hev8] at hres
        simp only [htw, ↓reduceDIte] at hres
        convert hres using 2
        exact F.hdepth n
      · intro hval a ha
        rcases (hedge_iff a).mp ha with ha_eq | ha_eq
        · have : a = ⟨w8, hw8⟩ := Fin.ext ha_eq
          rw [this, hev8]
          simp only [htw, ↓reduceDIte]
          convert hval using 2
          exact (F.hdepth n).symm
        · have : a = ⟨w0, hw0⟩ := Fin.ext ha_eq
          rw [this, hev0]
          simp [htw, htout]
    · simp only [htout, ↓reduceDIte]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, Bool.false_eq_true, iff_false, not_forall]
      refine ⟨⟨w0, hw0⟩, (hedge_iff ⟨w0, hw0⟩).mpr (Or.inr rfl), ?_⟩
      simp [hev0, htout]
  dsimp only [LayeredCircuit.evalNat]
  symm
  refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono (le_of_lt hCF_out_lt))
    (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · simp only [Finset.mem_sdiff, Finset.mem_range, not_lt] at ht
    rw [hbit t ht.1]
    simp [LayeredCircuit.evalOutBit, show ¬(t < (F.circ n).outWidth) by omega]
  · simp only [Finset.mem_range] at ht
    rw [hbit t (lt_trans ht hCF_out_lt)]

end Papers.lipics_mfcs_2024_10

