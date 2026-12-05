module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaehyun Koo, "An Optimal MPC Algorithm for
   Subunit-Monge Matrix Multiplication, with Applications to LIS", arXiv:2404.13486,
   https://arxiv.org/abs/2404.13486, DOI: https://doi.org/10.1145/3626183.3659974. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_13486.UnitMongeStep

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2404_13486.LCSReduction

/-!
# Main Theorem: Constant-Round Fully-Scalable MPC Unit-Monge Matrix Multiplication

This module recursively composes `unitMongeLevelProto` (`UnitMongeStep.lean`) over any admissible
fanout schedule `cs : List ℕ`, pads arbitrary problem sizes `1 ≤ n ≤ cs.prod * b` via `padPermId`,
instantiates the unified power-of-two schedule `chooseScaleSchedule`, and proves the Main Theorem
(`\label{thm:main}`, `main.tex:215-218, 355`) of Jaehyun Koo, *An Optimal MPC Algorithm for
Subunit-Monge Matrix Multiplication, with Applications to LIS* (`arXiv:2404.13486`).

## Main definitions

- `unitMongeRecRounds`, `unitMongeRecSpace`: exact round and space recurrences over recursion depth.
- `unitMongeRecProto`: recursive fixed-width Section 3 MPC protocol over `cs : List ℕ`.
- `unitMongePadProto`: arbitrary-`n` wrapper padding `n` to `cs.prod * b` via `padPermId`.
- `unitMongeConstRounds`, `unitMongeConstSpace`: `O_δ(1)` round and space constants.
- `unitMongeOnScheduleProto`: reusable `O_δ(1)`-round protocol on `chooseScaleSchedule δ`.

## Main results

- `permBoxdot_finCongr`: `permBoxdot` commutes with `finCongr`.
- `unitMongeRec_correct_and_space`: inductive correctness and space bound of `unitMongeRecProto`.
- `unitMongeOnSchedule_correct_and_space`: reusable subroutine specification for Section 4.
- `thm_main`: **Main Theorem** (`\label{thm:main}`, `main.tex:215-218, 355`).
-/

public section

namespace Papers.arxiv_2404_13486

section UnitMongeRecursion

/-- `permBoxdot` commutes with index reindexing via `finCongr`. -/
theorem permBoxdot_finCongr {n₁ n₂ : ℕ} (hEq : n₁ = n₂)
    (σA σB : Equiv.Perm (Fin n₁)) :
    let e : Fin n₁ ≃ Fin n₂ := finCongr hEq
    permBoxdot (e.symm.trans (σA.trans e)) (e.symm.trans (σB.trans e)) =
      e.symm.trans ((permBoxdot σA σB).trans e) := by
  subst hEq; simp

/-- Decode a length-`b` list of `w`-bit words into the unique `σ : Equiv.Perm (Fin b)` whose
`Fin b` encoding equals `ws`, if one exists. -/
private noncomputable def permFromWords (b w : ℕ) (ws : List (Fin (2 ^ w))) :
    Option (Equiv.Perm (Fin b)) := by
  classical
  exact if h : ∃ σ : Equiv.Perm (Fin b),
      ws = (List.finRange b).map (fun r : Fin b ↦ encodeNatWord w (σ r).val) then
    some (Classical.choose h)
  else none

private lemma permFromWords_eq_some {b w : ℕ} (hb_w : b < 2 ^ w) (σ : Equiv.Perm (Fin b)) :
    permFromWords b w ((List.finRange b).map fun r : Fin b ↦ encodeNatWord w (σ r).val) =
      some σ := by
  classical
  unfold permFromWords
  have hex : ∃ τ : Equiv.Perm (Fin b),
      (List.finRange b).map (fun r : Fin b ↦ encodeNatWord w (σ r).val) =
        (List.finRange b).map (fun r : Fin b ↦ encodeNatWord w (τ r).val) := ⟨σ, rfl⟩
  rw [dite_eq_left hex]; congr 1
  have hspec := Classical.choose_spec hex
  ext r
  have hget := congrArg (fun l ↦ l[r.val]?) hspec
  rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp)] at hget
  simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta,
    Option.some.injEq] at hget
  have hv := congrArg Fin.val hget
  rw [encodeNatWord_val (lt_trans (σ r).isLt hb_w),
    encodeNatWord_val (lt_trans (Classical.choose hex r).isLt hb_w)] at hv
  exact hv.symm

/-- Exact round count of `unitMongeRecProto` at recursion depth `d`. -/
def unitMongeRecRounds (L T : ℕ) : ℕ → ℕ
  | 0 => 1
  | d + 1 => levelRounds (d + 1) L T (unitMongeRecRounds L T d)

/-- Exact per-machine word-space bound of `unitMongeRecProto` at recursion depth `d`. -/
def unitMongeRecSpace (B L b : ℕ) : ℕ → ℕ
  | 0 => 2 * b
  | d + 1 => levelSpace B L b (unitMongeRecSpace B L b d)

/-- `unitMongeRecRounds` is monotone in `L`, `T`, and depth `d`. -/
theorem unitMongeRecRounds_mono {L₁ L₂ T₁ T₂ d₁ d₂ : ℕ}
    (hL : L₁ ≤ L₂) (hT : T₁ ≤ T₂) (hd : d₁ ≤ d₂) :
    unitMongeRecRounds L₁ T₁ d₁ ≤ unitMongeRecRounds L₂ T₂ d₂ := by
  have hstep : ∀ d, unitMongeRecRounds L₁ T₁ d ≤ unitMongeRecRounds L₂ T₂ d := by
    intro d; induction d with
    | zero => exact le_rfl
    | succ d ih =>
      simp only [unitMongeRecRounds, levelRounds_eq, stage1Rounds_eq, gridLineRounds_eq,
        enumActiveRounds_eq, assignSubgridsRounds_eq, fetchBoundariesRounds_eq, fetchSliceRounds_eq,
        solveMergeRounds_eq]
      have h4 : (2 * T₁ + 1) * (colSortRounds (d + 1) + 2 * L₁ + 14) ≤
          (2 * T₂ + 1) * (colSortRounds (d + 1) + 2 * L₂ + 14) :=
        Nat.mul_le_mul (by omega) (by omega)
      omega
  have hdepth : ∀ d, unitMongeRecRounds L₂ T₂ d ≤ unitMongeRecRounds L₂ T₂ (d + 1) := fun d ↦ by
    simp only [unitMongeRecRounds, levelRounds_eq, stage1Rounds_eq]; omega
  have hmono_d : ∀ a b : ℕ, a ≤ b → unitMongeRecRounds L₂ T₂ a ≤ unitMongeRecRounds L₂ T₂ b := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | @step k _ ih => exact le_trans ih (hdepth k)
  exact le_trans (hstep d₁) (hmono_d d₁ d₂ hd)

/-- Exponential-in-depth space bound:
`unitMongeRecSpace B L b d + 5 * b ≤ 2 ^ d * (levelLocalSpace B L b + 5 * b)`. -/
theorem unitMongeRecSpace_le {B L b : ℕ} (hb : 0 < b) :
    ∀ d : ℕ, unitMongeRecSpace B L b d + 5 * b ≤ 2 ^ d * (levelLocalSpace B L b + 5 * b) := by
  intro d; induction d with
  | zero =>
    simp only [unitMongeRecSpace, pow_zero, one_mul, levelLocalSpace_eq]; omega
  | succ d ih =>
    simp only [unitMongeRecSpace, levelSpace_eq, pow_succ']
    have hpow : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    rcases le_total (2 * (unitMongeRecSpace B L b d + 2 * b) + 1) (levelLocalSpace B L b) with
      h | h
    · rw [max_eq_right h]
      have h2 : 1 ≤ 2 * 2 ^ d := by omega
      exact le_mul_of_one_le_left (Nat.zero_le _) h2
    · rw [max_eq_left h]
      have h1 : 2 * (unitMongeRecSpace B L b d + 2 * b) + 1 + 5 * b ≤
          2 * (unitMongeRecSpace B L b d + 5 * b) := by omega
      have h2 : 2 * (unitMongeRecSpace B L b d + 5 * b) ≤
          2 * (2 ^ d * (levelLocalSpace B L b + 5 * b)) := Nat.mul_le_mul_left 2 ih
      rw [mul_assoc]; exact le_trans h1 h2

/-- `unitMongeRecSpace` is strictly increasing / non-decreasing in `d`. -/
theorem unitMongeRecSpace_mono_depth {B L b d : ℕ} :
    unitMongeRecSpace B L b d ≤ unitMongeRecSpace B L b (d + 1) := by
  simp only [unitMongeRecSpace, levelSpace_eq]
  exact le_trans (by omega) (le_max_left _ _)

/-- Recursive fixed-width Section 3 MPC protocol over any schedule `cs : List ℕ` with factors `≥ 2`.
- Base case `cs = []` (`m = 1`): 1-round local `permBoxdot`.
- Step case `cs = h :: cs_rest`: `unitMongeLevelProto`. -/
noncomputable def unitMongeRecProto (H G qG b T B L w : ℕ) :
    (cs : List ℕ) → (∀ c ∈ cs, 2 ≤ c) → MPCProtocol cs.prod (Fin (2 ^ w))
  | [], _ =>
    MPCProtocol.localStep fun _ mem ↦
      match permFromWords b w (mem.take b), permFromWords b w (mem.drop b) with
      | some σA, some σB => (List.finRange b).map fun r : Fin b ↦
          encodeNatWord w (permBoxdot σA σB r).val
      | _, _ => List.replicate b (encodeNatWord w 0)
  | h :: cs_rest, hcs2 =>
    let hh : 2 ≤ h := hcs2 h List.mem_cons_self
    let hcs2_rest : ∀ c ∈ cs_rest, 2 ≤ c := fun c hc ↦ hcs2 c (List.mem_cons_of_mem h hc)
    let hcs1_rest : ∀ c ∈ cs_rest, 1 ≤ c := fun c hc ↦ le_trans (by omega) (hcs2_rest c hc)
    unitMongeLevelProto h H G qG b T B L w hh cs_rest hcs1_rest
      (unitMongeRecProto H G qG b T B L w cs_rest hcs2_rest)
      (unitMongeRecRounds L T cs_rest.length)

/-- Inductive correctness and space bound for `unitMongeRecProto`. -/
theorem unitMongeRec_correct_and_space {H G qG b T B L w : ℕ}
    (hH4 : 4 ≤ H) (hG_eq : G = H ^ 10) (hb : 0 < b) (hB : 0 < B) (hL : 1 ≤ L)
    (cs : List ℕ)
    (hcs : ∀ c ∈ cs, 2 ≤ c ∧ c ≤ H)
    (hgrid : cs ≠ [] → b = qG * G ∧ 1 ≤ qG ∧ qG ≤ 1024 ∧ 1024 ≤ H ^ 5)
    (hmL : cs.prod ≤ B ^ L)
    (hnT : cs ≠ [] → cs.prod * b < H ^ T)
    (h10 : 10 < 2 ^ w) (hL_w : L < 2 ^ w) (hB_w : B < 2 ^ w) (hHT_w : H ^ T < 2 ^ w)
    (h25n_w : 25 * (cs.prod * b) + 2 < 2 ^ w)
    (hS_w : unitMongeRecSpace B L b cs.length < 2 ^ w)
    (σA σB : Equiv.Perm (Fin (cs.prod * b))) :
    let hcs2 : ∀ c ∈ cs, 2 ≤ c := fun c hc ↦ (hcs c hc).1
    let init : Fin cs.prod → List (Fin (2 ^ w)) := fun u ↦
      distArray b (fun r ↦ encodeNatWord w (σA r).val) u ++
        distArray b (fun r ↦ encodeNatWord w (σB r).val) u
    let P := unitMongeRecProto H G qG b T B L w cs hcs2
    let R := unitMongeRecRounds L T cs.length
    let S := unitMongeRecSpace B L b cs.length
    (∀ u : Fin cs.prod, P.run init R u =
      distArray b (fun r ↦ encodeNatWord w (permBoxdot σA σB r).val) u) ∧
    P.RespectsSpace init R S := by
  induction cs with
  | nil =>
    intro hcs2 init P R S
    have hb_w : b < 2 ^ w := by simp only [List.prod_nil, one_mul] at h25n_w; omega
    have hEq0 : ([] : List ℕ).prod * b = b := one_mul b
    let e : Fin (([] : List ℕ).prod * b) ≃ Fin b := finCongr hEq0
    let σA' : Equiv.Perm (Fin b) := e.symm.trans (σA.trans e)
    let σB' : Equiv.Perm (Fin b) := e.symm.trans (σB.trans e)
    have hdist0 : ∀ (σ : Equiv.Perm (Fin (([] : List ℕ).prod * b))) (u : Fin ([] : List ℕ).prod),
        distArray b (fun r ↦ encodeNatWord w (σ r).val) u =
          (List.finRange b).map fun r : Fin b ↦
            encodeNatWord w ((e.symm.trans (σ.trans e)) r).val := fun σ u ↦ by
      have hu : u.val = 0 := by have := u.isLt; simp at this; omega
      rw [distArray_eq_map_finRange hb]
      refine List.map_congr_left fun off _ ↦ ?_
      have harg : mulAddFin u off = e.symm off := Fin.ext (by
        rw [mulAddFin_val, hu, zero_mul, zero_add]; rfl)
      rw [harg]; rfl
    have hrun : ∀ u : Fin ([] : List ℕ).prod, P.run init 1 u =
        distArray b (fun r ↦ encodeNatWord w (permBoxdot σA σB r).val) u := fun u ↦ by
      dsimp only [P, unitMongeRecProto, init]
      rw [MPCProtocol.run_localStep,
        List.take_left' (distArray_length_eq hb _ u),
        List.drop_left' (distArray_length_eq hb _ u),
        hdist0 σA u, hdist0 σB u, permFromWords_eq_some hb_w σA', permFromWords_eq_some hb_w σB']
      rw [hdist0 (permBoxdot σA σB) u]
      dsimp only [σA', σB', e]
      rw [permBoxdot_finCongr hEq0 σA σB]
    refine ⟨hrun, MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        dsimp only [init, S]
        simp only [List.length_nil, unitMongeRecSpace]
        rw [List.length_append, distArray_length_eq hb, distArray_length_eq hb]; omega)
      (fun u ↦ by
        have h' := hrun u; dsimp only [P, unitMongeRecProto] at h'
        rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [S]
        simp only [List.length_nil, unitMongeRecSpace]
        rw [distArray_length_eq hb]; omega)⟩
  | cons h cs_rest ih =>
    intro hcs2 init P R S
    have hne : h :: cs_rest ≠ [] := List.cons_ne_nil h cs_rest
    rcases hgrid hne with ⟨hbEq, hqG, hqG_le, h1024⟩
    have hh : 2 ≤ h := (hcs h List.mem_cons_self).1
    have hhH : h ≤ H := (hcs h List.mem_cons_self).2
    have hG : 0 < G := by rw [hG_eq]; positivity
    have hq_fit : 2 * (qG + 1) * h * h * H ≤ b := by
      have h1' : 2 * (qG + 1) ≤ 4 * qG := by omega
      have h2' : 2 * (qG + 1) * h * h * H ≤ 4 * qG * H * H * H := by
        have ha := Nat.mul_le_mul h1' hhH
        have hb' := Nat.mul_le_mul ha hhH
        exact Nat.mul_le_mul_right H hb'
      have h3' : 4 * qG * H * H * H = qG * (4 * H ^ 3) := by ring
      have h4' : 4 * H ^ 3 ≤ H ^ 10 := by
        calc 4 * H ^ 3 ≤ H * H ^ 3 := Nat.mul_le_mul_right _ hH4
          _ = H ^ 4 := by ring
          _ ≤ H ^ 10 := Nat.pow_le_pow_right (by omega) (by omega)
      have h5' : qG * (4 * H ^ 3) ≤ qG * H ^ 10 := Nat.mul_le_mul_left qG h4'
      rw [hbEq, hG_eq]; omega
    have hcs_adm : ∀ c ∈ (h :: cs_rest), 2 ≤ c ∧ 2 * c ^ 2 ≤ 2 * b := fun c hc ↦ by
      rcases hcs c hc with ⟨hc2, hcH⟩
      refine ⟨hc2, ?_⟩
      have h1' : c ^ 2 ≤ G := by
        rw [hG_eq]
        calc c ^ 2 ≤ H ^ 2 := Nat.pow_le_pow_left hcH 2
          _ ≤ H ^ 10 := Nat.pow_le_pow_right (by omega) (by omega)
      have h2' : G ≤ b := by rw [hbEq]; exact Nat.le_mul_of_pos_left G hqG
      omega
    have hcs_rest : ∀ c ∈ cs_rest, 2 ≤ c ∧ c ≤ H := fun c hc ↦ hcs c (List.mem_cons_of_mem h hc)
    have hrest_le : cs_rest.prod ≤ (h :: cs_rest).prod := by
      rw [List.prod_cons]; exact Nat.le_mul_of_pos_left _ (by omega)
    have hrest_b_le : cs_rest.prod * b ≤ (h :: cs_rest).prod * b := Nat.mul_le_mul_right b hrest_le
    have hS_rest_w : unitMongeRecSpace B L b cs_rest.length < 2 ^ w :=
      lt_of_le_of_lt unitMongeRecSpace_mono_depth hS_w
    have hrec : ∀ σa σb : Equiv.Perm (Fin (cs_rest.prod * b)),
        let initRec : Fin cs_rest.prod → List (Fin (2 ^ w)) := fun i ↦
          distArray b (fun r ↦ encodeNatWord w (σa r).val) i ++
            distArray b (fun r ↦ encodeNatWord w (σb r).val) i
        (∀ i : Fin cs_rest.prod,
          (unitMongeRecProto H G qG b T B L w cs_rest fun c hc ↦ (hcs_rest c hc).1).run
            initRec (unitMongeRecRounds L T cs_rest.length) i =
            distArray b (fun r ↦ encodeNatWord w (permBoxdot σa σb r).val) i) ∧
        (unitMongeRecProto H G qG b T B L w cs_rest fun c hc ↦ (hcs_rest c hc).1).RespectsSpace
          initRec (unitMongeRecRounds L T cs_rest.length)
          (unitMongeRecSpace B L b cs_rest.length) := fun σa σb ↦
      ih hcs_rest (fun _ ↦ ⟨hbEq, hqG, hqG_le, h1024⟩) (le_trans hrest_le hmL)
        (fun _ ↦ lt_of_le_of_lt hrest_b_le (hnT hne)) (by omega) hS_rest_w σa σb
    exact unitMongeLevel_correct_and_space hh hH4 hb hG hqG hB hL hbEq hq_fit cs_rest hcs_adm
      hmL (hnT hne) h10 hL_w hB_w hHT_w h25n_w hS_w
      (unitMongeRecProto H G qG b T B L w cs_rest fun c hc ↦ (hcs_rest c hc).1) hrec σA σB

end UnitMongeRecursion

section PaddingAndMainTheorem

/-- Pad arbitrary `n`-element permutation inputs (`1 ≤ n ≤ cs.prod * b`) to `cs.prod * b` via
`padPermId`, run `unitMongeRecProto`, and restrict the output back to `Fin n`. -/
noncomputable def unitMongePadProto (n H G qG b T B L w : ℕ) (cs : List ℕ)
    (hcs2 : ∀ c ∈ cs, 2 ≤ c) : MPCProtocol cs.prod (Fin (2 ^ w)) :=
  let m := cs.prod
  let pre : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    let lenU := min b (n - u.val * b)
    let aS := mem.take lenU
    let bS := mem.drop lenU
    let padS := (List.finRange (b - lenU)).map fun d ↦
      encodeNatWord w (u.val * b + lenU + d.val)
    (aS ++ padS) ++ (bS ++ padS)
  let core := unitMongeRecProto H G qG b T B L w cs hcs2
  let post : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    mem.take (min b (n - u.val * b))
  pre.seq 1 (core.seq (unitMongeRecRounds L T cs.length) post)

/-- Correctness and space bound for `unitMongePadProto` on arbitrary `1 ≤ n ≤ cs.prod * b`. -/
theorem unitMongePad_correct_and_space {n H G qG b T B L w : ℕ}
    (hH4 : 4 ≤ H) (hG_eq : G = H ^ 10) (hb : 0 < b) (hB : 0 < B) (hL : 1 ≤ L)
    (cs : List ℕ) (hnm : n ≤ cs.prod * b)
    (hcs : ∀ c ∈ cs, 2 ≤ c ∧ c ≤ H)
    (hgrid : cs ≠ [] → b = qG * G ∧ 1 ≤ qG ∧ qG ≤ 1024 ∧ 1024 ≤ H ^ 5)
    (hmL : cs.prod ≤ B ^ L)
    (hnT : cs ≠ [] → cs.prod * b < H ^ T)
    (h10 : 10 < 2 ^ w) (hL_w : L < 2 ^ w) (hB_w : B < 2 ^ w) (hHT_w : H ^ T < 2 ^ w)
    (h25n_w : 25 * (cs.prod * b) + 2 < 2 ^ w)
    (hS_w : unitMongeRecSpace B L b cs.length < 2 ^ w)
    (σA σB : Equiv.Perm (Fin n)) :
    let hcs2 : ∀ c ∈ cs, 2 ≤ c := fun c hc ↦ (hcs c hc).1
    let init : Fin cs.prod → List (Fin (2 ^ w)) := fun u ↦
      distArray b (fun r ↦ encodeNatWord w (σA r).val) u ++
        distArray b (fun r ↦ encodeNatWord w (σB r).val) u
    let P := unitMongePadProto n H G qG b T B L w cs hcs2
    let R := unitMongeRecRounds L T cs.length + 2
    let S := unitMongeRecSpace B L b cs.length
    (∀ u : Fin cs.prod, P.run init R u =
      distArray b (fun r ↦ encodeNatWord w (permBoxdot σA σB r).val) u) ∧
    P.RespectsSpace init R S := by
  intro hcs2 init P R S
  let m := cs.prod
  have hS_ge2b : 2 * b ≤ S := by
    dsimp only [S]; cases cs with
    | nil => exact le_rfl
    | cons _ t =>
      simp only [List.length_cons, unitMongeRecSpace, levelSpace_eq]
      exact le_trans (by rw [levelLocalSpace_eq]; omega) (le_max_right _ _)
  let rPad := m * b - n
  have hEq : n + rPad = m * b := Nat.add_sub_of_le hnm
  let ePad : Fin (n + rPad) ≃ Fin (m * b) := finCongr hEq
  let padPerm : Equiv.Perm (Fin n) → Equiv.Perm (Fin (m * b)) := fun σ ↦
    ePad.symm.trans ((blockDiag2 σ (Equiv.refl (Fin rPad))).trans ePad)
  have hlen_dist : ∀ (σ : Equiv.Perm (Fin n)) (u : Fin m),
      (distArray b (fun r : Fin n ↦ encodeNatWord w (σ r).val) u).length =
        min b (n - u.val * b) := fun σ u ↦ by
    rw [distArray_eq_drop_take hb, List.length_take, List.length_drop, List.length_ofFn]
  have hpad_slice : ∀ (σ : Equiv.Perm (Fin n)) (u : Fin m),
      let lenU := min b (n - u.val * b)
      distArray b (fun r : Fin n ↦ encodeNatWord w (σ r).val) u ++
        (List.finRange (b - lenU)).map (fun d ↦ encodeNatWord w (u.val * b + lenU + d.val)) =
      distArray b (fun r : Fin (m * b) ↦ encodeNatWord w (padPerm σ r).val) u := by
    intro σ u lenU
    have hlen_lhs : (distArray b (fun r : Fin n ↦ encodeNatWord w (σ r).val) u ++
        (List.finRange (b - lenU)).map (fun d ↦ encodeNatWord w (u.val * b + lenU + d.val))).length
        = b := by
      rw [List.length_append, hlen_dist, List.length_map, List.length_finRange]; omega
    rw [distArray_eq_map_finRange hb]
    refine List.ext_getElem (by rw [hlen_lhs, List.length_map, List.length_finRange])
      fun i h1' h2' ↦ ?_
    have hi : i < b := by simpa using h2'
    rw [List.getElem_map, List.getElem_finRange]
    have hmul_val : (mulAddFin u ⟨i, hi⟩).val = u.val * b + i := mulAddFin_val u ⟨i, hi⟩
    have hpad_val : (padPerm σ (mulAddFin u ⟨i, hi⟩)).val =
        if h : u.val * b + i < n then (σ ⟨u.val * b + i, h⟩).val else u.val * b + i := by
      change (blockDiag2 σ (Equiv.refl (Fin rPad))
        (ePad.symm (mulAddFin u ⟨i, hi⟩))).val = _
      rw [blockDiag2_apply_val]
      have harg : (ePad.symm (mulAddFin u ⟨i, hi⟩)).val = u.val * b + i := hmul_val
      simp only [harg, Equiv.refl_apply]
      split_ifs with hlt_n
      · rfl
      · omega
    by_cases hlt : i < lenU
    · have hlt_n : u.val * b + i < n := by dsimp only [lenU] at hlt; omega
      have hlt_l : i < (distArray b (fun r : Fin n ↦ encodeNatWord w (σ r).val) u).length := by
        rw [hlen_dist σ u]; exact hlt
      rw [List.getElem_append_left hlt_l]
      have hdt : (distArray b (fun r : Fin n ↦ encodeNatWord w (σ r).val) u)[i]'hlt_l =
          encodeNatWord w (σ ⟨u.val * b + i, hlt_n⟩).val := by
        simp only [distArray_eq_drop_take hb, List.getElem_take, List.getElem_drop,
          List.getElem_ofFn]
      rw [hdt]; simp only [Fin.cast_mk]; rw [hpad_val, dite_eq_left hlt_n]
    · have hge_n : ¬ u.val * b + i < n := by dsimp only [lenU] at hlt; omega
      have hge_l : (distArray b (fun r : Fin n ↦ encodeNatWord w (σ r).val) u).length ≤ i := by
        rw [hlen_dist σ u]; omega
      rw [List.getElem_append_right hge_l, List.getElem_map, List.getElem_finRange]
      simp only [Fin.cast_mk]
      have hidx_eq : u.val * b + lenU +
          (i - (distArray b (fun r : Fin n ↦ encodeNatWord w (σ r).val) u).length) =
          u.val * b + i := by rw [hlen_dist σ u]; omega
      rw [hidx_eq, hpad_val, dite_eq_right hge_n]
  have htake_pad : ∀ (σ : Equiv.Perm (Fin n)) (u : Fin m),
      (distArray b (fun r : Fin (m * b) ↦ encodeNatWord w (padPerm σ r).val) u).take
        (min b (n - u.val * b)) =
      distArray b (fun r : Fin n ↦ encodeNatWord w (σ r).val) u := fun σ u ↦ by
    rw [← hpad_slice σ u, List.take_left' (hlen_dist σ u)]
  let pre : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    let lenU := min b (n - u.val * b)
    let aS := mem.take lenU; let bS := mem.drop lenU
    let padS := (List.finRange (b - lenU)).map fun d ↦ encodeNatWord w (u.val * b + lenU + d.val)
    (aS ++ padS) ++ (bS ++ padS)
  let core := unitMongeRecProto H G qG b T B L w cs hcs2
  let post : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    mem.take (min b (n - u.val * b))
  let st1 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    distArray b (fun r ↦ encodeNatWord w (padPerm σA r).val) u ++
      distArray b (fun r ↦ encodeNatWord w (padPerm σB r).val) u
  have hpre_run : pre.run init 1 = st1 := funext fun u ↦ by
    rw [MPCProtocol.run_localStep]; dsimp only [init, st1]
    rw [List.take_left' (hlen_dist σA u), List.drop_left' (hlen_dist σA u),
      hpad_slice σA u, hpad_slice σB u]
  have hpre_sp : pre.RespectsSpace init 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        dsimp only [init]; rw [List.length_append, hlen_dist, hlen_dist]; omega)
      (fun u ↦ by
        have h' := congrFun hpre_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [st1]; rw [List.length_append, distArray_length_eq hb, distArray_length_eq hb]
        omega)
  have hcore := unitMongeRec_correct_and_space hH4 hG_eq hb hB hL cs hcs hgrid hmL hnT
    h10 hL_w hB_w hHT_w h25n_w hS_w (padPerm σA) (padPerm σB)
  have hprod_pad : permBoxdot (padPerm σA) (padPerm σB) = padPerm (permBoxdot σA σB) := by
    dsimp only [padPerm]
    rw [permBoxdot_finCongr hEq, permBoxdot_blockDiag2, permBoxdot_refl]
  have hcore_run : core.run st1 (unitMongeRecRounds L T cs.length) = fun u ↦
      distArray b (fun r ↦ encodeNatWord w (padPerm (permBoxdot σA σB) r).val) u :=
    funext fun u ↦ by rw [hcore.1 u, hprod_pad]
  have hpost_run : post.run (fun u ↦
      distArray b (fun r ↦ encodeNatWord w (padPerm (permBoxdot σA σB) r).val) u) 1 = fun u ↦
      distArray b (fun r ↦ encodeNatWord w (permBoxdot σA σB r).val) u :=
    funext fun u ↦ by rw [MPCProtocol.run_localStep, htake_pad]
  have hpost_sp : post.RespectsSpace (fun u ↦
      distArray b (fun r ↦ encodeNatWord w (padPerm (permBoxdot σA σB) r).val) u) 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by rw [distArray_length_eq hb]; omega)
      (fun u ↦ by rw [htake_pad, hlen_dist]; omega)
  have hRsplit : R = 1 + (unitMongeRecRounds L T cs.length + 1) := by dsimp only [R]; omega
  refine ⟨fun u ↦ ?_, ?_⟩
  · rw [hRsplit]; dsimp only [P]; unfold unitMongePadProto
    change (pre.seq 1 (core.seq (unitMongeRecRounds L T cs.length) post)).run init _ u = _
    rw [MPCProtocol.run_seq, hpre_run, MPCProtocol.run_seq, hcore_run, hpost_run]
  · rw [hRsplit]; dsimp only [P]; unfold unitMongePadProto
    change (pre.seq 1 (core.seq (unitMongeRecRounds L T cs.length) post)).RespectsSpace init _ S
    refine MPCProtocol.respectsSpace_seq hpre_sp ?_; rw [hpre_run]
    refine MPCProtocol.respectsSpace_seq hcore.2 ?_; rw [hcore_run]
    exact hpost_sp

/-- Constant round count `O_δ(1)` for unit-Monge matrix multiplication at scalability `δ ∈ (0, 1)`.
-/
noncomputable def unitMongeConstRounds (δ : ℝ) : ℕ :=
  unitMongeRecRounds (scaleDepthBound δ + 1) (scaleDepthBound δ + 16) (scaleDepthBound δ) + 2

/-- Constant per-machine space multiplier `C_s(δ)` for unit-Monge matrix multiplication at
scalability `δ ∈ (0, 1)`. -/
noncomputable def unitMongeConstSpace (δ : ℝ) : ℕ :=
  2 ^ scaleDepthBound δ *
    (160 * (scaleDepthBound δ + 2) * 5 + 5400) * max 2 (scaleSmallBound δ)

/-- Constant bit-width multiplier `C_w(δ)` for unit-Monge matrix multiplication at scalability
`δ ∈ (0, 1)`. -/
noncomputable def unitMongeWordCoeff (δ : ℝ) : ℕ :=
  20 * scaleWordCoeff δ + 3 * scaleDepthBound δ + 40

/-- Universal word-capacity lemma for `unitMongePadProto` on `chooseScaleSchedule δ` at any
word width `w ≥ unitMongeWordCoeff δ * (Nat.log 2 (n + 2) + 1)`. -/
theorem unitMongeSchedule_word_capacity {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {n w : ℕ} (hn : 1 ≤ n) (hw : unitMongeWordCoeff δ * (Nat.log 2 (n + 2) + 1) ≤ w) :
    let sch := chooseScaleSchedule δ hδ0 hδ1 n hn
    let L := scaleDepthBound δ + 1
    let T := sch.cs.length + 16
    10 < 2 ^ w ∧ L < 2 ^ w ∧ sch.H < 2 ^ w ∧ sch.H ^ T < 2 ^ w ∧
    25 * (sch.cs.prod * sch.b) + 2 < 2 ^ w ∧
    unitMongeRecSpace sch.H L sch.b sch.cs.length < 2 ^ w ∧
    (sch.cs ≠ [] → sch.cs.prod * sch.b < sch.H ^ T) ∧
    unitMongeRecSpace sch.H L sch.b sch.cs.length ≤
      unitMongeConstSpace δ * ⌈(n : ℝ) ^ (1 - δ)⌉₊ := by
  intro sch L T
  have hspec := chooseScaleSchedule_spec hδ0 hδ1 hn
  have hcap := scaleWord_capacity hδ0 hδ1 hn
  set D := scaleDepthBound δ
  set N0 := scaleSmallBound δ
  set l := Nat.log 2 (n + 2) + 1
  set w₀ := scaleWordCoeff δ * l
  have hl_ge : 2 ≤ l := by
    have h1 : 2 ^ 1 ≤ n + 2 := by omega
    have h2 := Nat.log_mono_right (b := 2) h1
    rw [Nat.log_pow (show 1 < 2 by decide)] at h2
    dsimp only [l]; omega
  have hlen_le : sch.cs.length ≤ D := hspec.1
  have hw_ge : 20 * w₀ + 3 * D + 40 ≤ w := by
    have hdef : unitMongeWordCoeff δ * l =
        20 * w₀ + (3 * D + 40) * l := by dsimp only [unitMongeWordCoeff, w₀, D]; ring
    have hmul : (3 * D + 40) * 1 ≤ (3 * D + 40) * l := Nat.mul_le_mul_left _ (by omega)
    omega
  have hw0_le_w : w₀ ≤ w := by omega
  have h2w0_le : 2 ^ w₀ ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw0_le_w
  have hprod_lt_HT : sch.cs ≠ [] → sch.cs.prod * sch.b < sch.H ^ T := fun hne ↦ by
    rcases sch.hgrid hne with ⟨hbEq, _, hqG_le⟩
    have h1024 := hspec.2.2.2.2.2 hne
    have hb_le : sch.b ≤ sch.H ^ 15 := by
      rw [hbEq, sch.hG]
      calc sch.qG * sch.H ^ 10 ≤ 1024 * sch.H ^ 10 := Nat.mul_le_mul_right _ hqG_le
        _ ≤ sch.H ^ 5 * sch.H ^ 10 := Nat.mul_le_mul_right _ h1024
        _ = sch.H ^ 15 := by rw [← pow_add]
    have hprod_le : sch.cs.prod * sch.b ≤ sch.H ^ (sch.cs.length + 15) := by
      calc sch.cs.prod * sch.b ≤ sch.H ^ sch.cs.length * sch.H ^ 15 :=
            Nat.mul_le_mul sch.prod_le_H_pow hb_le
        _ = sch.H ^ (sch.cs.length + 15) := (pow_add ..).symm
    exact lt_of_le_of_lt hprod_le
      (Nat.pow_lt_pow_right (by have := sch.hH; omega) (by dsimp only [T]; omega))
  have hHT_w : sch.H ^ T < 2 ^ w := by
    have hT_le : T ≤ 17 * L := by dsimp only [T, L]; omega
    have hHL_lt : sch.H ^ L < 2 ^ w₀ := hcap.2.2.2.1
    calc sch.H ^ T ≤ sch.H ^ (17 * L) := Nat.pow_le_pow_right (by have := sch.hH; omega) hT_le
      _ = (sch.H ^ L) ^ 17 := by rw [← pow_mul, mul_comm]
      _ < (2 ^ w₀) ^ 17 := Nat.pow_lt_pow_left hHL_lt (by decide)
      _ = 2 ^ (w₀ * 17) := (pow_mul 2 w₀ 17).symm
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) (by omega)
  have h25n_w : 25 * (sch.cs.prod * sch.b) + 2 < 2 ^ w := by
    have hm2b : sch.cs.prod * (2 * sch.b) + 1 < 2 ^ w₀ := hcap.2.2.1
    have h1 : 25 * (sch.cs.prod * sch.b) + 2 ≤ 16 * (sch.cs.prod * (2 * sch.b) + 1) := by
      have : 16 * (sch.cs.prod * (2 * sch.b) + 1) = 32 * (sch.cs.prod * sch.b) + 16 := by ring
      omega
    calc 25 * (sch.cs.prod * sch.b) + 2 ≤ 16 * (sch.cs.prod * (2 * sch.b) + 1) := h1
      _ < 2 ^ 4 * 2 ^ w₀ := Nat.mul_lt_mul_of_pos_left hm2b (by decide)
      _ = 2 ^ (4 + w₀) := (pow_add 2 4 w₀).symm
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) (by omega)
  have hloc_le : levelLocalSpace sch.H L sch.b + 5 * sch.b ≤
      (160 * (D + 2) * 5 + 5400) * sch.b := by
    have hH_le_b4 : sch.H ≤ sch.b + 4 := hspec.2.2.2.1
    have hHb : sch.H ≤ 5 * sch.b := by have := sch.hb; omega
    have hL_eq : L + 1 = D + 2 := rfl
    have h1 : (L + 1) * sch.H ≤ (D + 2) * (5 * sch.b) :=
      Nat.mul_le_mul (by omega) hHb
    have h2 : 160 * ((L + 1) * sch.H + 2) ≤ 160 * (D + 2) * 5 * sch.b + 320 := by
      have ha : 160 * ((L + 1) * sch.H) ≤ 160 * ((D + 2) * (5 * sch.b)) :=
        Nat.mul_le_mul_left 160 h1
      have hb : 160 * ((D + 2) * (5 * sch.b)) = 160 * (D + 2) * 5 * sch.b := by ring
      omega
    have h3 : 320 + 5000 * sch.b + 64 + 5 * sch.b ≤ 5400 * sch.b := by have := sch.hb; omega
    have h4 : (160 * (D + 2) * 5 + 5400) * sch.b =
        160 * (D + 2) * 5 * sch.b + 5400 * sch.b := by ring
    rw [levelLocalSpace_eq]; omega
  have hsp_le_b : unitMongeRecSpace sch.H L sch.b sch.cs.length ≤
      2 ^ D * (160 * (D + 2) * 5 + 5400) * sch.b := by
    have h1 := unitMongeRecSpace_le (B := sch.H) (L := L) sch.hb sch.cs.length
    have h2 : 2 ^ sch.cs.length ≤ 2 ^ D := Nat.pow_le_pow_right (by omega) hlen_le
    calc unitMongeRecSpace sch.H L sch.b sch.cs.length
        ≤ 2 ^ sch.cs.length * (levelLocalSpace sch.H L sch.b + 5 * sch.b) := by omega
      _ ≤ 2 ^ D * ((160 * (D + 2) * 5 + 5400) * sch.b) := Nat.mul_le_mul h2 hloc_le
      _ = 2 ^ D * (160 * (D + 2) * 5 + 5400) * sch.b := by ring
  have hsp_le_const : unitMongeRecSpace sch.H L sch.b sch.cs.length ≤
      unitMongeConstSpace δ * ⌈(n : ℝ) ^ (1 - δ)⌉₊ := by
    dsimp only [unitMongeConstSpace]
    calc unitMongeRecSpace sch.H L sch.b sch.cs.length
        ≤ 2 ^ D * (160 * (D + 2) * 5 + 5400) * sch.b := hsp_le_b
      _ ≤ 2 ^ D * (160 * (D + 2) * 5 + 5400) * (max 2 N0 * ⌈(n : ℝ) ^ (1 - δ)⌉₊) :=
          Nat.mul_le_mul_left _ hspec.2.2.1
      _ = 2 ^ D * (160 * (D + 2) * 5 + 5400) * max 2 N0 * ⌈(n : ℝ) ^ (1 - δ)⌉₊ := by ring
  have hsp_w : unitMongeRecSpace sch.H L sch.b sch.cs.length < 2 ^ w := by
    have hcoeff_lt : 2 ^ D * (160 * (D + 2) * 5 + 5400) < 2 ^ (2 * D + 16) := by
      have hlin : 160 * (D + 2) * 5 + 5400 < 2 ^ (D + 16) := by
        have h1 : 160 * (D + 2) * 5 + 5400 ≤ 8192 * (D + 2) := by omega
        have h2 : D + 2 < 2 ^ (D + 2) := Nat.lt_two_pow_self
        calc 160 * (D + 2) * 5 + 5400 ≤ 8192 * (D + 2) := h1
          _ < 2 ^ 13 * 2 ^ (D + 2) := Nat.mul_lt_mul_of_pos_left h2 (by decide)
          _ = 2 ^ (D + 15) := by rw [← pow_add]; congr 1; omega
          _ ≤ 2 ^ (D + 16) := Nat.pow_le_pow_right (by omega) (by omega)
      calc 2 ^ D * (160 * (D + 2) * 5 + 5400) < 2 ^ D * 2 ^ (D + 16) :=
            Nat.mul_lt_mul_of_pos_left hlin (Nat.two_pow_pos D)
        _ = 2 ^ (2 * D + 16) := by rw [← pow_add]; congr 1; omega
    have h2b_lt : 2 * sch.b + 1 < 2 ^ w₀ := hcap.2.1
    have hb_lt : sch.b < 2 ^ w₀ := by omega
    calc unitMongeRecSpace sch.H L sch.b sch.cs.length
        ≤ 2 ^ D * (160 * (D + 2) * 5 + 5400) * sch.b := hsp_le_b
      _ < 2 ^ (2 * D + 16) * 2 ^ w₀ := Nat.mul_lt_mul_of_lt_of_lt hcoeff_lt hb_lt
      _ = 2 ^ (2 * D + 16 + w₀) := (pow_add ..).symm
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) (by omega)
  have h10_w : 10 < 2 ^ w :=
    lt_of_lt_of_le (lt_of_lt_of_le (by omega) (le_of_lt hcap.2.2.2.2)) h2w0_le
  have hL_w : L < 2 ^ w := lt_of_lt_of_le (lt_of_lt_of_le (by dsimp only [L]; omega)
    (le_of_lt hcap.2.2.2.2)) h2w0_le
  have hH_w : sch.H < 2 ^ w := lt_of_lt_of_le (lt_of_le_of_lt
    (le_self_pow₀ (by have := sch.hH; omega) (by omega)) hcap.2.2.2.1) h2w0_le
  exact ⟨h10_w, hL_w, hH_w, hHT_w, h25n_w, hsp_w, hprod_lt_HT, hsp_le_const⟩

/-- Reusable `O_δ(1)`-round unit-Monge multiplication protocol on `chooseScaleSchedule δ`
padded to uniform round count `unitMongeConstRounds δ`. -/
noncomputable def unitMongeOnScheduleProto (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (n : ℕ) (hn : 1 ≤ n) (w : ℕ) :
    MPCProtocol (chooseScaleSchedule δ hδ0 hδ1 n hn).cs.prod (Fin (2 ^ w)) :=
  let sch := chooseScaleSchedule δ hδ0 hδ1 n hn
  let L := scaleDepthBound δ + 1
  let T := sch.cs.length + 16
  let P0 := unitMongePadProto n sch.H sch.G sch.qG sch.b T sch.H L w sch.cs
    (fun c hc ↦ (sch.hcs c hc).1)
  P0.padRounds (unitMongeRecRounds L T sch.cs.length + 2)

/-- Reusable correctness and space specification of `unitMongeOnScheduleProto` at any word width
`w ≥ unitMongeWordCoeff δ * (Nat.log 2 (n + 2) + 1)`. -/
theorem unitMongeOnSchedule_correct_and_space {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {n w : ℕ} (hn : 1 ≤ n) (hw : unitMongeWordCoeff δ * (Nat.log 2 (n + 2) + 1) ≤ w)
    (σA σB : Equiv.Perm (Fin n)) :
    let sch := chooseScaleSchedule δ hδ0 hδ1 n hn
    let init : Fin sch.cs.prod → List (Fin (2 ^ w)) := fun u ↦
      distArray sch.b (fun r ↦ encodeNatWord w (σA r).val) u ++
        distArray sch.b (fun r ↦ encodeNatWord w (σB r).val) u
    let P := unitMongeOnScheduleProto δ hδ0 hδ1 n hn w
    let R := unitMongeConstRounds δ
    let S := unitMongeConstSpace δ * ⌈(n : ℝ) ^ (1 - δ)⌉₊
    (∀ u : Fin sch.cs.prod, P.run init R u =
      distArray sch.b (fun r ↦ encodeNatWord w (permBoxdot σA σB r).val) u) ∧
    P.RespectsSpace init R S := by
  intro sch init P R S
  have hspec := chooseScaleSchedule_spec hδ0 hδ1 hn
  have hcap := unitMongeSchedule_word_capacity hδ0 hδ1 hn hw
  let L := scaleDepthBound δ + 1
  let T := sch.cs.length + 16
  have hlen_le : sch.cs.length ≤ scaleDepthBound δ := hspec.1
  have hpad := unitMongePad_correct_and_space (n := n) (H := sch.H) (G := sch.G) (qG := sch.qG)
    (b := sch.b) (T := T) (B := sch.H) (L := L) (w := w) sch.hH sch.hG sch.hb
    (by have := sch.hH; omega) (by dsimp only [L]; omega) sch.cs sch.hnm sch.hcs
    (fun hne ↦ by
      rcases sch.hgrid hne with ⟨h1, h2, h3⟩
      exact ⟨h1, h2, h3, hspec.2.2.2.2.2 hne⟩)
    (le_trans sch.prod_le_H_pow (Nat.pow_le_pow_right (by have := sch.hH; omega)
      (le_trans hlen_le (Nat.le_succ _))))
    hcap.2.2.2.2.2.2.1
    hcap.1 hcap.2.1 hcap.2.2.1 hcap.2.2.2.1 hcap.2.2.2.2.1 hcap.2.2.2.2.2.1 σA σB
  have hR_le : unitMongeRecRounds L T sch.cs.length + 2 ≤ R := by
    dsimp only [R, unitMongeConstRounds]
    exact Nat.add_le_add_right
      (unitMongeRecRounds_mono le_rfl (by dsimp only [T]; omega) hlen_le) 2
  refine ⟨fun u ↦ ?_, ?_⟩
  · dsimp only [P, unitMongeOnScheduleProto]
    rw [MPCProtocol.run_padRounds _ _ hR_le]
    exact hpad.1 u
  · dsimp only [P, unitMongeOnScheduleProto]
    exact MPCProtocol.respectsSpace_padRounds
      (MPCProtocol.respectsSpace_mono hpad.2 hcap.2.2.2.2.2.2.2) hR_le

/-- **Main Theorem (Unit-Monge Matrix Multiplication in `O(1)` MPC Rounds)**
(`\label{thm:main}`, `main.tex:215-218, 355`):
for every constant `0 < δ < 1`, there exist `O_δ(1)` rounds `R` and constants `C_m, C_s, C_w`
(`1 ≤ C_w`) such that for every `n ≥ 1` and every word bit-width `w ≥ C_w * (Nat.log 2 (n + 2) + 1)`
(in particular `w = Θ_δ(log n)` bits, guaranteeing `n + 2 < 2 ^ w`), there is a uniform
deterministic `R`-round MPC protocol on `m ≤ C_m * ⌈n ^ δ⌉₊` machines and
`s ≤ C_s * ⌈n ^ (1 - δ)⌉₊` local space (`O_δ(n)` total space) over `w`-bit words (`Fin (2 ^ w)`)
that computes the implicit unit-Monge matrix product `P_C = P_A ⊞ P_B` (`permBoxdot σA σB`) for
every pair of permutation matrices `σA, σB` of size `n`. -/
theorem thm_main (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ R C_m C_s C_w : ℕ, 1 ≤ C_w ∧ ∀ (n : ℕ), 1 ≤ n →
      ∀ (w : ℕ), C_w * (Nat.log 2 (n + 2) + 1) ≤ w →
        ∃ (m b s : ℕ) (P : MPCProtocol m (Fin (2 ^ w))),
          0 < m ∧ 0 < b ∧ n ≤ m * b ∧
          m ≤ C_m * ⌈(n : ℝ) ^ δ⌉₊ ∧
          s ≤ C_s * ⌈(n : ℝ) ^ (1 - δ)⌉₊ ∧
          ∀ σA σB : Equiv.Perm (Fin n),
            let init : Fin m → List (Fin (2 ^ w)) := fun u ↦
              distArray b (fun r ↦ encodeNatWord w (σA r).val) u ++
                distArray b (fun r ↦ encodeNatWord w (σB r).val) u
            (∀ u : Fin m, P.run init R u =
              distArray b (fun r ↦ encodeNatWord w (permBoxdot σA σB r).val) u) ∧
            P.RespectsSpace init R s := by
  refine ⟨unitMongeConstRounds δ, 2, unitMongeConstSpace δ, unitMongeWordCoeff δ,
    by dsimp only [unitMongeWordCoeff]; omega, fun n hn w hw ↦ ?_⟩
  let sch := chooseScaleSchedule δ hδ0 hδ1 n hn
  have hspec := chooseScaleSchedule_spec hδ0 hδ1 hn
  refine ⟨sch.cs.prod, sch.b, unitMongeConstSpace δ * ⌈(n : ℝ) ^ (1 - δ)⌉₊,
    unitMongeOnScheduleProto δ hδ0 hδ1 n hn w,
    sch.prod_pos, sch.hb, sch.hnm, hspec.2.1, le_rfl, fun σA σB ↦ ?_⟩
  exact unitMongeOnSchedule_correct_and_space hδ0 hδ1 hn hw σA σB

end PaddingAndMainTheorem

end Papers.arxiv_2404_13486
