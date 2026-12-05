module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Caroline Brosse, Nicolas Martins, Nicolas Nisse, Rudini Sampaio,
"The Graph Coloring Game on $4\times n$-Grids", arXiv:2412.17668 (v1),
https://arxiv.org/abs/2412.17668v1. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2412_17668.Case3GammaBeta
import Mathlib.Tactic.FinCases

/-!
# Case 3 Merging Moves: Configuration $\alpha$

Formalization of Case $3\alpha$ (subcases $3\alpha 1$–$3\alpha 6$, including the
$\Lambda \to \Lambda_2$ and $\Lambda' \to \Lambda'_2$ upgrades when Case $3\alpha 5$ colors
column `sp.col - 2` of an active $\Lambda$-family configuration) of Alice's winning $4$-coloring
strategy on $P_4 \square P_n$ (`arXiv:2412.17668v1`, Section 3).

## Main declarations

- `step_case3_alpha`: Case $3\alpha$ (empty column separating two $\alpha$-borders)

## Source correspondence

Corresponds to Case $3\alpha$ (Figure `fig-case7a`, subcases $3\alpha 1$–$3\alpha 6$) and the
$\Lambda / \Lambda'$ upgrade remark at the end of Case 3 in `arXiv:2412.17668v1`, Section 3
(`Graph coloring game in P_4 \times P_n`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_17668

open SimpleGraph

/-! ### 1. Local Helpers and Case $3\alpha 5$ Special-Configuration Upgrade -/

section Alpha5Upgrade

private lemma flipRow_cases_a (hf : Bool) (r : Fin 4) :
    r = flipRow hf 0 ∨ r = flipRow hf 1 ∨ r = flipRow hf 2 ∨ r = flipRow hf 3 := by
  have h := (flipRow_flipRow hf r).symm
  generalize flipRow hf r = k at h
  fin_cases k
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

private lemma colAt_ne_some_empty_a {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {k : ℤ}
    (h : ColEmpty c k) (r a : Fin 4) : colAt c r k ≠ some a := by
  rw [h r]; simp

private lemma isSafe_of_colAt_a {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {r : Fin 4} {k : Fin n} {a : Fin 4} (h : colAt c r k = some a) :
    IsSafeVertex c (r, k) :=
  isSafeVertex_of_isSome (by rw [← colAt_fin c, h]; rfl)

private lemma not_isSafe_gamma_like_a {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {hf isR : Bool} {k : Fin n} (h0 : 0 < k.val) (hn : k.val + 1 < n)
    (h1 : colAt c (flipRow hf 1) k = none)
    (hv : colAt c (flipRow hf 2) k = none ∨ colAt c (flipRow hf 0) k = none)
    (hm : colAt c (flipRow hf 1) ((k : ℤ) - stepDir isR) = none)
    (hp : colAt c (flipRow hf 1) ((k : ℤ) + stepDir isR) = none) :
    ¬ IsSafeVertex c (flipRow hf 1, k) := by
  have hlr : colAt c (flipRow hf 1) ((k : ℤ) - 1) = none ∧
      colAt c (flipRow hf 1) ((k : ℤ) + 1) = none := by
    cases isR
    · simp only [stepDir_false, sub_neg_eq_add, ← sub_eq_add_neg] at hm hp; exact ⟨hp, hm⟩
    · simp only [stepDir_true] at hm hp; exact ⟨hm, hp⟩
  refine not_isSafeVertex_flip1_of_three_none h0 hn h1 ?_
  rcases hv with h2 | h0'
  · exact Or.inl ⟨h2, hlr.1, hlr.2⟩
  · exact Or.inr (Or.inl ⟨h0', hlr.1, hlr.2⟩)

/-- Upgrades an active `.L` (resp. `.LP`) special configuration whose `sp.col - 2` equals `j2`
into `.L2` (resp. `.LP2`) when Case $3\alpha 5$ colors `(r2, j2)`. -/
private def upgradeLambda (j2 : ℤ) (sp : SpecialConfig) : SpecialConfig :=
  if (sp.col : ℤ) - 2 = j2 then
    match sp.kind with
    | .L => { sp with kind := .L2 }
    | .LP => { sp with kind := .LP2 }
    | _ => sp
  else sp

private lemma upgradeLambda_sickCoord (j2 : ℤ) (sp : SpecialConfig) :
    (upgradeLambda j2 sp).sickCoord = sp.sickCoord := by
  unfold upgradeLambda; split_ifs
  · cases hk : sp.kind
    · rfl
    · rfl
    · rfl
    · rw [SpecialConfig.sickCoord_of_L2 (sp := { sp with kind := .L2 }) rfl,
        SpecialConfig.sickCoord_of_L hk]
    · rfl
    · rw [SpecialConfig.sickCoord_of_LP2 (sp := { sp with kind := .LP2 }) rfl,
        SpecialConfig.sickCoord_of_LP hk]
    · rfl
  · rfl

private lemma upgradeLambda_col (j2 : ℤ) (sp : SpecialConfig) :
    (upgradeLambda j2 sp).col = sp.col := by
  unfold upgradeLambda; split_ifs
  · cases sp.kind <;> rfl
  · rfl

private lemma upgradeLambda_isLambda {j2 : ℤ} {sp : SpecialConfig} (h : sp.kind.IsLambda) :
    (upgradeLambda j2 sp).kind.IsLambda := by
  unfold upgradeLambda; split_ifs
  · cases hk : sp.kind <;> simp [hk] at h ⊢
  · exact h

private lemma lambda_align_j2 {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {hf hfL : Bool} {j2 : Fin n} {a aL : Fin 4}
    (h1j2 : colAt c (flipRow hf 1) j2 = some a) (h2j2 : colAt c (flipRow hf 2) j2 = none)
    (hm1 : colAt c (flipRow hfL 1) j2 = some aL) :
    hfL = hf ∧ aL = a := by
  cases h1 : hfL <;> cases h2 : hf <;>
    simp only [h1, h2, flipRow_false, flipRow_true_1, flipRow_true_2] at h1j2 h2j2 hm1
  · rw [h1j2] at hm1; exact ⟨rfl, (Option.some.inj hm1).symm⟩
  · rw [h2j2] at hm1; cases hm1
  · rw [h2j2] at hm1; cases hm1
  · rw [h1j2] at hm1; exact ⟨rfl, (Option.some.inj hm1).symm⟩

/-- Preserves every `sp ∈ specials` under the Case $3\alpha 5$ move `(vB, aB)` at `(r3, j2 - 1)`
and `(vA, aB)` at `(r2, j2)`, dissolving `.D` configs whose `sp.col + 3` became occupied and
upgrading `.L`/`.LP` configs with `sp.col - 2 = j2` to `.L2`/`.LP2`. -/
private lemma specialConfig_valid_or_upgrade_alpha5 {n : ℕ}
    {c : Fin 4 × Fin n → Option (Fin 4)} {docs docs₁ : DoctorMap n}
    {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB : Fin 4 × Fin n} {aB : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hnb : ¬ InBlock c vB.2) (hnoSpec : ∀ sp ∈ specials, ¬ sp.HitsCase1 c vB)
    {j j2 : Fin n} {hf : Bool} {a : Fin 4}
    (hstepL : (j : ℤ) + 1 = (vB.2 : ℤ)) (hstepR : (vB.2 : ℤ) + 1 = (j2 : ℤ))
    (hem_j3 : ColEmpty c ((j2 : ℤ) + 1))
    (h0j2 : colAt c (flipRow hf 0) j2 = none) (h1j2 : colAt c (flipRow hf 1) j2 = some a)
    (h2j2 : colAt c (flipRow hf 2) j2 = none) (haB_ne : aB ≠ a)
    (hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
      (Function.update c vB (some aB)) (flipRow hf 2, j2) aB)
    (hdocs₁_clean : ∀ v x,
      cleanDocs (Function.update (Function.update c vB (some aB)) (flipRow hf 2, j2) (some aB))
        docs v = some x → docs₁ v = some x)
    (hdocs₁_new : ∀ v, IsDoctor docs₁ v → IsDoctor docs v ∨ v.2 = vB.2)
    {sp : SpecialConfig} (hmem : sp ∈ specials) :
    let c₂ := Function.update (Function.update c vB (some aB)) (flipRow hf 2, j2) (some aB)
    (upgradeLambda j2 sp).Valid c₂ docs₁ ∨
    (sp.kind = .D ∧
      (DeltaDissolvable c₂ docs₁ sp ∨
        ∃ v : Fin 4 × Fin n, sp.sickCoord = (v.1, (v.2 : ℤ)) ∧
          (IsSafeVertex c₂ v ∨ IsSoundVertex docs₁ v))) := by
  let vA : Fin 4 × Fin n := (flipRow hf 2, j2)
  let c₂ := Function.update (Function.update c vB (some aB)) vA (some aB)
  have hc₂ : (pathGraph 4 □ pathGraph n).IsProperPartialColoring c₂ :=
    (h.proper.update_of_isLegalColorMove hB).update_of_isLegalColorMove hA
  have hB_emp : ColEmpty c vB.2 := by by_contra hne; exact hnb (Or.inl hne)
  have hext : ∀ u x, c u = some x → c₂ u = some x := fun _ _ hu ↦ ext_of_two_moves hB hA hu
  have hsome : ∀ {r : Fin 4} {k : ℤ} {x : Fin 4}, colAt c r k = some x → colAt c₂ r k = some x := by
    intro r k x hck; have hb := colAt_eq_some_imp_bounds hck
    rw [colAt_of_bounds c r hb.1 hb.2] at hck
    rw [colAt_of_bounds c₂ r hb.1 hb.2]; exact hext _ _ hck
  have hnone_of_ne : ∀ {r : Fin 4} {k : ℤ},
      k ≠ (vB.2 : ℤ) → k ≠ (j2 : ℤ) → colAt c r k = none → colAt c₂ r k = none := by
    intro r k hkB hkA hck; rw [colAt_two_of_col_ne c hkB hkA aB aB]; exact hck
  have hemp_of_ne : ∀ {k : ℤ}, k ≠ (vB.2 : ℤ) → k ≠ (j2 : ℤ) → ColEmpty c k → ColEmpty c₂ k :=
    fun hkB hkA hk r ↦ hnone_of_ne hkB hkA (hk r)
  have hne_col_of_ne : ∀ {k : ℤ}, ¬ ColEmpty c k → ¬ ColEmpty c₂ k :=
    fun hk ↦ not_colEmpty_of_two_moves hB hA hk
  have hne_j2_step : ∀ {k : ℤ} (s : Bool), ¬ ColEmpty c (k + stepDir s) → k ≠ (j2 : ℤ) := by
    intro k s hne eq; cases s
    · simp only [stepDir_false, ← sub_eq_add_neg] at hne
      exact hne (by rwa [eq, show (j2 : ℤ) - 1 = (vB.2 : ℤ) by omega])
    · simp only [stepDir_true] at hne; exact hne (by rwa [eq])
  have hne_j2_neg_step : ∀ {k : ℤ} (s : Bool), ¬ ColEmpty c (k - stepDir s) → k ≠ (j2 : ℤ) := by
    intro k s hne eq; cases s
    · simp only [stepDir_false, sub_neg_eq_add] at hne; exact hne (by rwa [eq])
    · simp only [stepDir_true] at hne
      exact hne (by rwa [eq, show (j2 : ℤ) - 1 = (vB.2 : ℤ) by omega])
  have hnd_ne_B : ∀ {v : Fin 4 × Fin n}, (v.2 : ℤ) ≠ (vB.2 : ℤ) →
      ¬ IsDoctor docs v → ¬ IsDoctor docs₁ v := fun {v} hne h0 h1 ↦
    (hdocs₁_new v h1).elim h0 fun hB' ↦ hne (by rw [hB'])
  have hsp := h.validSpecials hmem
  have hnh := hnoSpec sp hmem
  cases hk : sp.kind
  · have hup : upgradeLambda j2 sp = sp := by unfold upgradeLambda; split_ifs <;> simp [hk]
    rw [hup]; rw [SpecialConfig.valid_D_iff hk] at hsp
    obtain ⟨hb, x, y, hxy, h0, h2, h01, h11, h21, h31, h02, h12, h22, h32, he3, hd0, hd2⟩ := hsp
    have hne1B : (sp.col : ℤ) + 1 ≠ (vB.2 : ℤ) := fun e ↦
      not_colEmpty_of_colAt_eq_some h11 (e.symm ▸ hB_emp)
    have hne2B : (sp.col : ℤ) + 2 ≠ (vB.2 : ℤ) := fun e ↦
      not_colEmpty_of_colAt_eq_some h12 (e.symm ▸ hB_emp)
    have hne1A : (sp.col : ℤ) + 1 ≠ (j2 : ℤ) := hne_j2_neg_step true
      (by simp only [stepDir_true, add_sub_cancel_right]; exact not_colEmpty_of_colAt_eq_some h0)
    have hne2A : (sp.col : ℤ) + 2 ≠ (j2 : ℤ) := hne_j2_neg_step true
      (by simp only [stepDir_true, show (sp.col : ℤ) + 2 - 1 = (sp.col : ℤ) + 1 by omega]
          exact not_colEmpty_of_colAt_eq_some h11)
    by_cases he3' : ColEmpty c₂ ((sp.col : ℤ) + 3)
    · left; rw [SpecialConfig.valid_D_iff hk]
      refine ⟨hb, x, y, hxy, hsome h0, hsome h2, hnone_of_ne hne1B hne1A h01, hsome h11,
        hnone_of_ne hne1B hne1A h21, hnone_of_ne hne1B hne1A h31, hnone_of_ne hne2B hne2A h02,
        hsome h12, hnone_of_ne hne2B hne2A h22, hsome h32, he3',
        hnd_ne_B (by dsimp; omega) hd0, hnd_ne_B (by dsimp; omega) hd2⟩
    · right; refine ⟨rfl, ?_⟩
      let psick : Fin 4 × Fin n := (flipRow sp.hflip 2, ⟨sp.col + 1, by omega⟩)
      by_cases hdone : IsSafeVertex c₂ psick ∨ IsSoundVertex docs₁ psick
      · exact Or.inr ⟨psick, by simp [SpecialConfig.sickCoord_of_D hk, psick], hdone⟩
      · push Not at hdone; obtain ⟨hns_p, hnsd_p⟩ := hdone
        have hnsd_old : ¬ IsSoundVertex docs psick := fun hsd ↦ by
          obtain ⟨⟨x₁, x₂⟩, hx⟩ := Option.isSome_iff_exists.mp hsd
          have hd1 := hdocs₁_clean psick (x₁, x₂) ((cleanDocs_eq_some_iff ..).mpr ⟨hns_p, hx⟩)
          exact hnsd_p (by simp [hd1])
        exact Or.inl ⟨hk, hb, x, y, hxy, hsome h0, hsome h2, hnone_of_ne hne1B hne1A h01,
          hsome h11, hnone_of_ne hne1B hne1A h21, hnone_of_ne hne1B hne1A h31,
          hnone_of_ne hne2B hne2A h02, hsome h12, hnone_of_ne hne2B hne2A h22, hsome h32, he3',
          hnd_ne_B (by dsimp; omega) (h.not_isDoctor_delta_r3 hmem hk (hb := hb) hnsd_old),
          hnd_ne_B (by dsimp; omega) hd2⟩
  · have hup : upgradeLambda j2 sp = sp := by unfold upgradeLambda; split_ifs <;> simp [hk]
    rw [hup]; left; rw [SpecialConfig.valid_DP_iff hk] at hsp ⊢
    obtain ⟨hb, x, hm2, hm1, hsafe, h0, h3, h1, h2, h01, h11, h21, h31,
      h02, h12, h22, h32, h13, hd0, hd1⟩ := hsp
    let d := stepDir sp.isRight
    have hneB_m : (sp.col : ℤ) - d ≠ (vB.2 : ℤ) := fun e ↦
      not_colEmpty_of_colAt_eq_some hm2 (e.symm ▸ hB_emp)
    have hneB_0 : (sp.col : ℤ) ≠ (vB.2 : ℤ) := fun e ↦
      not_colEmpty_of_colAt_eq_some h0 (e.symm ▸ hB_emp)
    have hneB_1 : (sp.col : ℤ) + d ≠ (vB.2 : ℤ) := fun e ↦
      not_colEmpty_of_colAt_eq_some h21 (e.symm ▸ hB_emp)
    have hneB_2 : (sp.col : ℤ) + 2 * d ≠ (vB.2 : ℤ) := fun e ↦
      not_colEmpty_of_colAt_eq_some h02 (e.symm ▸ hB_emp)
    have hneA_m : (sp.col : ℤ) - d ≠ (j2 : ℤ) := hne_j2_step sp.isRight
      (by rw [show (sp.col : ℤ) - d + stepDir sp.isRight = (sp.col : ℤ) by simp [d]]
          exact not_colEmpty_of_colAt_eq_some h0)
    have hneA_0 : (sp.col : ℤ) ≠ (j2 : ℤ) := hne_j2_step sp.isRight
      (not_colEmpty_of_colAt_eq_some h21)
    have hneA_1 : (sp.col : ℤ) + d ≠ (j2 : ℤ) := hne_j2_neg_step sp.isRight
      (by rw [show (sp.col : ℤ) + d - stepDir sp.isRight = (sp.col : ℤ) by simp [d]]
          exact not_colEmpty_of_colAt_eq_some h0)
    have hneA_2 : (sp.col : ℤ) + 2 * d ≠ (j2 : ℤ) := hne_j2_neg_step sp.isRight
      (by rw [show (sp.col : ℤ) + 2 * d - stepDir sp.isRight = (sp.col : ℤ) + d by
            dsimp only [d]; omega]
          exact not_colEmpty_of_colAt_eq_some h21)
    have hcol_b : 0 < sp.col ∧ sp.col + 1 < n := by
      cases hsr : sp.isRight <;> simp only [hsr, stepDir_true, stepDir_false] at hb <;> omega
    have h1_b : 0 < ((sp.col : ℤ) + d).toNat ∧ ((sp.col : ℤ) + d).toNat + 1 < n ∧
        ((((sp.col : ℤ) + d).toNat : ℤ) = (sp.col : ℤ) + d) := by
      cases hsr : sp.isRight <;> simp only [d, hsr, stepDir_true, stepDir_false] at hb ⊢ <;> omega
    have hm1' := hnone_of_ne hneB_m hneA_m hm1
    have h1' := hnone_of_ne hneB_0 hneA_0 h1; have h2' := hnone_of_ne hneB_0 hneA_0 h2
    have h01' := hnone_of_ne hneB_1 hneA_1 h01; have h11' := hnone_of_ne hneB_1 hneA_1 h11
    have h31' := hnone_of_ne hneB_1 hneA_1 h31; have h12' := hnone_of_ne hneB_2 hneA_2 h12
    have hns0 : ¬ IsSafeVertex c₂ (flipRow sp.hflip 1, ⟨sp.col, by omega⟩) :=
      not_isSafe_gamma_like_a (isR := sp.isRight) hcol_b.1 hcol_b.2 h1' (Or.inl h2') hm1' h11'
    have hns1 : ¬ IsSafeVertex c₂ (flipRow sp.hflip 1, ⟨((sp.col : ℤ) + d).toNat, by omega⟩) :=
      not_isSafe_gamma_like_a (isR := sp.isRight) h1_b.1 h1_b.2.1
        (by rw [show ((⟨((sp.col : ℤ) + d).toNat, by omega⟩ : Fin n) : ℤ) = (sp.col : ℤ) + d from
          h1_b.2.2]; exact h11')
        (Or.inr (by rw [show ((⟨((sp.col : ℤ) + d).toNat, by omega⟩ : Fin n) : ℤ) =
          (sp.col : ℤ) + d from h1_b.2.2]; exact h01'))
        (by rw [show ((⟨((sp.col : ℤ) + d).toNat, by omega⟩ : Fin n) : ℤ) - d = (sp.col : ℤ) by
          have := h1_b.2.2; dsimp only; omega]; exact h1')
        (by rw [show ((⟨((sp.col : ℤ) + d).toNat, by omega⟩ : Fin n) : ℤ) + d =
          (sp.col : ℤ) + 2 * d by have := h1_b.2.2; dsimp only; omega]; exact h12')
    exact ⟨hb, x, hsome hm2, hm1', hsafe.mono hc₂ hext, hsome h0, hsome h3, h1', h2',
      h01', h11', hsome h21, h31', hsome h02, h12', hnone_of_ne hneB_2 hneA_2 h22,
      hnone_of_ne hneB_2 hneA_2 h32, hsome h13,
      hd0.imp (fun hd ↦ hdocs₁_clean _ _ ((cleanDocs_eq_some_iff ..).mpr ⟨hns0, hd⟩))
        (fun hd ↦ hdocs₁_clean _ _ ((cleanDocs_eq_some_iff ..).mpr ⟨hns0, hd⟩)),
      hd1.imp (fun hd ↦ hdocs₁_clean _ _ ((cleanDocs_eq_some_iff ..).mpr ⟨hns1, hd⟩))
        (fun hd ↦ hdocs₁_clean _ _ ((cleanDocs_eq_some_iff ..).mpr ⟨hns1, hd⟩))⟩
  · have hup : upgradeLambda j2 sp = sp := by unfold upgradeLambda; split_ifs <;> simp [hk]
    rw [hup]; left; rw [SpecialConfig.valid_DP2_iff hk] at hsp ⊢
    obtain ⟨hb, x, y, hxy, hm2, hm1, hsafe, h0, h3, h1, h2, h01, h11, h21, h31, h02, h12, hd0⟩ :=
      hsp
    let d := stepDir sp.isRight
    have hneB_m : (sp.col : ℤ) - d ≠ (vB.2 : ℤ) := fun e ↦
      not_colEmpty_of_colAt_eq_some hm2 (e.symm ▸ hB_emp)
    have hneB_0 : (sp.col : ℤ) ≠ (vB.2 : ℤ) := fun e ↦
      not_colEmpty_of_colAt_eq_some h0 (e.symm ▸ hB_emp)
    have hneB_1 : (sp.col : ℤ) + d ≠ (vB.2 : ℤ) := fun e ↦
      not_colEmpty_of_colAt_eq_some h21 (e.symm ▸ hB_emp)
    have hneA_m : (sp.col : ℤ) - d ≠ (j2 : ℤ) := hne_j2_step sp.isRight
      (by rw [show (sp.col : ℤ) - d + stepDir sp.isRight = (sp.col : ℤ) by simp [d]]
          exact not_colEmpty_of_colAt_eq_some h0)
    have hneA_0 : (sp.col : ℤ) ≠ (j2 : ℤ) := hne_j2_step sp.isRight
      (not_colEmpty_of_colAt_eq_some h21)
    have hneA_1 : (sp.col : ℤ) + d ≠ (j2 : ℤ) := hne_j2_neg_step sp.isRight
      (by rw [show (sp.col : ℤ) + d - stepDir sp.isRight = (sp.col : ℤ) by simp [d]]
          exact not_colEmpty_of_colAt_eq_some h0)
    have hcol_b : 0 < sp.col ∧ sp.col + 1 < n := by
      cases hsr : sp.isRight <;> simp only [hsr, stepDir_true, stepDir_false] at hb <;> omega
    have hm1' := hnone_of_ne hneB_m hneA_m hm1
    have h1' := hnone_of_ne hneB_0 hneA_0 h1; have h2' := hnone_of_ne hneB_0 hneA_0 h2
    have h11' := hnone_of_ne hneB_1 hneA_1 h11
    have hns0 : ¬ IsSafeVertex c₂ (flipRow sp.hflip 1, ⟨sp.col, by omega⟩) :=
      not_isSafe_gamma_like_a (isR := sp.isRight) hcol_b.1 hcol_b.2 h1' (Or.inl h2') hm1' h11'
    exact ⟨hb, x, y, hxy, hsome hm2, hm1', hsafe.mono hc₂ hext, hsome h0, hsome h3, h1', h2',
      hnone_of_ne hneB_1 hneA_1 h01, h11', hsome h21, hnone_of_ne hneB_1 hneA_1 h31,
      hsome h02, hsome h12,
      hd0.imp (fun hd ↦ hdocs₁_clean _ _ ((cleanDocs_eq_some_iff ..).mpr ⟨hns0, hd⟩))
        (fun hd ↦ hdocs₁_clean _ _ ((cleanDocs_eq_some_iff ..).mpr ⟨hns0, hd⟩))⟩
  · rw [SpecialConfig.valid_L_iff hk] at hsp
    rw [SpecialConfig.hitsCase1_L_iff hk] at hnh
    obtain ⟨hb, x, y, hxy, h0, h2, h3, h1, hemp, hm1, hm3, hd1, hd0, hd2, hm0, hm2, e, hey, hp1⟩ :=
      hsp
    have hneB_m1 : (sp.col : ℤ) - 1 ≠ (vB.2 : ℤ) := fun eq ↦ hnh (Or.inr (Or.inl eq.symm))
    have hneB_0 : (sp.col : ℤ) ≠ (vB.2 : ℤ) := fun eq ↦ hnh (Or.inl eq.symm)
    have hneB_m2 : (sp.col : ℤ) - 2 ≠ (vB.2 : ℤ) := fun eq ↦
      not_colEmpty_of_colAt_eq_some hm1 (eq.symm ▸ hB_emp)
    have hneA_0 : (sp.col : ℤ) ≠ (j2 : ℤ) := hne_j2_step true (not_colEmpty_of_colAt_eq_some hp1)
    have hneA_m1 : (sp.col : ℤ) - 1 ≠ (j2 : ℤ) := fun eq ↦
      not_colEmpty_of_colAt_eq_some h1j2 (eq ▸ hemp)
    left
    by_cases hhit : (sp.col : ℤ) - 2 = (j2 : ℤ)
    · have hup : upgradeLambda j2 sp = { sp with kind := .L2 } := by
        unfold upgradeLambda; simp [hhit, hk]
      rw [hup, SpecialConfig.valid_L2_iff rfl]
      obtain ⟨hfl, rfl⟩ := lambda_align_j2 h1j2 h2j2 (hhit ▸ hm1)
      have h0j2_c₂ : colAt c₂ (flipRow sp.hflip 0) ((sp.col : ℤ) - 2) = none := by
        rw [hhit, hfl, colAt_two_of_ne c
          (fun q ↦ by have := (Prod.mk.inj q).2; omega)
          (fun q ↦ flipRow_ne_of_ne hf (by decide) (Prod.mk.inj q).1)]; exact h0j2
      have h2j2_c₂ : colAt c₂ (flipRow sp.hflip 2) ((sp.col : ℤ) - 2) = some aB := by
        rw [hhit, hfl]; exact colAt_two_self_A c vB vA aB aB
      have hne3 : ¬ ColEmpty c₂ ((sp.col : ℤ) - 3) := by
        rw [show (sp.col : ℤ) - 3 = (vB.2 : ℤ) by omega]
        exact not_colEmpty_of_colAt_eq_some (colAt_two_self_B c
          (fun q ↦ by have := congrArg (fun k : Fin n ↦ (k : ℤ)) (Prod.mk.inj q).2; omega) aB aB)
      exact ⟨⟨by dsimp; omega, hb.2⟩, x, y, hxy, hsome h0, hsome h2, hsome h3,
        hnone_of_ne hneB_0 hneA_0 h1, hemp_of_ne hneB_m1 hneA_m1 hemp, hsome hm1, hsome hm3,
        hnd_ne_B (by dsimp; omega) hd1, hnd_ne_B (by dsimp; omega) hd0,
        hnd_ne_B (by dsimp; omega) hd2, hne3, Or.inl ⟨h0j2_c₂, aB, haB_ne, h2j2_c₂⟩,
        e, hey, hsome hp1⟩
    · have hup : upgradeLambda j2 sp = sp := by unfold upgradeLambda; simp [hhit]
      rw [hup, SpecialConfig.valid_L_iff hk]
      exact ⟨hb, x, y, hxy, hsome h0, hsome h2, hsome h3, hnone_of_ne hneB_0 hneA_0 h1,
        hemp_of_ne hneB_m1 hneA_m1 hemp, hsome hm1, hsome hm3, hnd_ne_B (by dsimp; omega) hd1,
        hnd_ne_B (by dsimp; omega) hd0, hnd_ne_B (by dsimp; omega) hd2,
        hnone_of_ne hneB_m2 hhit hm0, hnone_of_ne hneB_m2 hhit hm2, e, hey, hsome hp1⟩
  · have hup : upgradeLambda j2 sp = sp := by unfold upgradeLambda; split_ifs <;> simp [hk]
    rw [hup]; left; rw [SpecialConfig.valid_L2_iff hk] at hsp ⊢
    rw [SpecialConfig.hitsCase1_L2_iff hk] at hnh
    obtain ⟨hb, x, y, hxy, h0, h2, h3, h1, hemp, hm1, hm3, hd1, hd0, hd2, hne3, hcol2, e, hey,
      hp1⟩ := hsp
    have hneB_m1 : (sp.col : ℤ) - 1 ≠ (vB.2 : ℤ) := fun eq ↦ hnh (Or.inr (Or.inl eq.symm))
    have hneB_0 : (sp.col : ℤ) ≠ (vB.2 : ℤ) := fun eq ↦ hnh (Or.inl eq.symm)
    have hneB_m2 : (sp.col : ℤ) - 2 ≠ (vB.2 : ℤ) := fun eq ↦
      not_colEmpty_of_colAt_eq_some hm1 (eq.symm ▸ hB_emp)
    have hneA_0 : (sp.col : ℤ) ≠ (j2 : ℤ) := hne_j2_step true (not_colEmpty_of_colAt_eq_some hp1)
    have hneA_m1 : (sp.col : ℤ) - 1 ≠ (j2 : ℤ) := fun eq ↦
      not_colEmpty_of_colAt_eq_some h1j2 (eq ▸ hemp)
    have hneA_m2 : (sp.col : ℤ) - 2 ≠ (j2 : ℤ) := hne_j2_neg_step true
      (by simp only [stepDir_true, show (sp.col : ℤ) - 2 - 1 = (sp.col : ℤ) - 3 by omega]
          exact hne3)
    exact ⟨hb, x, y, hxy, hsome h0, hsome h2, hsome h3, hnone_of_ne hneB_0 hneA_0 h1,
      hemp_of_ne hneB_m1 hneA_m1 hemp, hsome hm1, hsome hm3, hnd_ne_B (by dsimp; omega) hd1,
      hnd_ne_B (by dsimp; omega) hd0, hnd_ne_B (by dsimp; omega) hd2, hne_col_of_ne hne3,
      hcol2.imp
        (fun ⟨hm0, e', hea, hm2⟩ ↦ ⟨hnone_of_ne hneB_m2 hneA_m2 hm0, e', hea, hsome hm2⟩)
        (fun ⟨hm2, e', hea, hm0⟩ ↦ ⟨hnone_of_ne hneB_m2 hneA_m2 hm2, e', hea, hsome hm0⟩),
      e, hey, hsome hp1⟩
  · rw [SpecialConfig.valid_LP_iff hk] at hsp
    rw [SpecialConfig.hitsCase1_LP_iff hk] at hnh
    obtain ⟨hb, x, y, hxy, h0, h2, h3, h1, hemp, hm1, hm3, hd1, hd0, hd2, hm0, hm2,
      hp0, hp1, hp2, hp3, hsafe, hdocs1⟩ := hsp
    have hneB_p1 : (sp.col : ℤ) + 1 ≠ (vB.2 : ℤ) := fun eq ↦ hnh (Or.inl eq.symm)
    have hneB_0 : (sp.col : ℤ) ≠ (vB.2 : ℤ) := fun eq ↦ hnh (Or.inr (Or.inl eq.symm))
    have hneB_m1 : (sp.col : ℤ) - 1 ≠ (vB.2 : ℤ) := fun eq ↦ hnh (Or.inr (Or.inr (Or.inl eq.symm)))
    have hneB_m2 : (sp.col : ℤ) - 2 ≠ (vB.2 : ℤ) := fun eq ↦
      not_colEmpty_of_colAt_eq_some hm1 (eq.symm ▸ hB_emp)
    have hneA_0 : (sp.col : ℤ) ≠ (j2 : ℤ) := hne_j2_step true (not_colEmpty_of_colAt_eq_some hp3)
    have hneA_p1 : (sp.col : ℤ) + 1 ≠ (j2 : ℤ) := hne_j2_neg_step true
      (by simp only [stepDir_true, add_sub_cancel_right]; exact not_colEmpty_of_colAt_eq_some h0)
    have hneA_m1 : (sp.col : ℤ) - 1 ≠ (j2 : ℤ) := fun eq ↦
      not_colEmpty_of_colAt_eq_some h1j2 (eq ▸ hemp)
    have h1' := hnone_of_ne hneB_0 hneA_0 h1
    have hp0' := hnone_of_ne hneB_p1 hneA_p1 hp0
    have hp1' := hnone_of_ne hneB_p1 hneA_p1 hp1
    have hp2' := hnone_of_ne hneB_p1 hneA_p1 hp2
    have hns1 : ¬ IsSafeVertex c₂ (flipRow sp.hflip 1, ⟨sp.col + 1, by omega⟩) :=
      not_isSafeVertex_flip1_of_three_none (by dsimp; omega) (by dsimp; omega)
        (by simpa [Nat.cast_add] using hp1')
        (Or.inr (Or.inr ⟨by simpa [Nat.cast_add] using hp0',
          by simpa [Nat.cast_add] using hp2',
          by rwa [show ((⟨sp.col + 1, by omega⟩ : Fin n) : ℤ) - 1 = (sp.col : ℤ) by dsimp; omega]⟩))
    have hdocs1' := hdocs1.imp
      (fun hd ↦ hdocs₁_clean _ _ ((cleanDocs_eq_some_iff ..).mpr ⟨hns1, hd⟩))
      (fun hd ↦ hdocs₁_clean _ _ ((cleanDocs_eq_some_iff ..).mpr ⟨hns1, hd⟩))
    left
    by_cases hhit : (sp.col : ℤ) - 2 = (j2 : ℤ)
    · have hup : upgradeLambda j2 sp = { sp with kind := .LP2 } := by
        unfold upgradeLambda; simp [hhit, hk]
      rw [hup, SpecialConfig.valid_LP2_iff rfl]
      obtain ⟨hfl, rfl⟩ := lambda_align_j2 h1j2 h2j2 (hhit ▸ hm1)
      have h0j2_c₂ : colAt c₂ (flipRow sp.hflip 0) ((sp.col : ℤ) - 2) = none := by
        rw [hhit, hfl, colAt_two_of_ne c
          (fun q ↦ by have := (Prod.mk.inj q).2; omega)
          (fun q ↦ flipRow_ne_of_ne hf (by decide) (Prod.mk.inj q).1)]; exact h0j2
      have h2j2_c₂ : colAt c₂ (flipRow sp.hflip 2) ((sp.col : ℤ) - 2) = some aB := by
        rw [hhit, hfl]; exact colAt_two_self_A c vB vA aB aB
      have hne3 : ¬ ColEmpty c₂ ((sp.col : ℤ) - 3) := by
        rw [show (sp.col : ℤ) - 3 = (vB.2 : ℤ) by omega]
        exact not_colEmpty_of_colAt_eq_some (colAt_two_self_B c
          (fun q ↦ by have := congrArg (fun k : Fin n ↦ (k : ℤ)) (Prod.mk.inj q).2; omega) aB aB)
      exact ⟨⟨by dsimp; omega, hb.2⟩, x, y, hxy, hsome h0, hsome h2, hsome h3, h1',
        hemp_of_ne hneB_m1 hneA_m1 hemp, hsome hm1, hsome hm3,
        hnd_ne_B (by dsimp; omega) hd1, hnd_ne_B (by dsimp; omega) hd0,
        hnd_ne_B (by dsimp; omega) hd2, hne3, Or.inl ⟨h0j2_c₂, aB, haB_ne, h2j2_c₂⟩,
        hp0', hp1', hp2', hsome hp3, hsafe.mono hc₂ hext, hdocs1'⟩
    · have hup : upgradeLambda j2 sp = sp := by unfold upgradeLambda; simp [hhit]
      rw [hup, SpecialConfig.valid_LP_iff hk]
      exact ⟨hb, x, y, hxy, hsome h0, hsome h2, hsome h3, h1', hemp_of_ne hneB_m1 hneA_m1 hemp,
        hsome hm1, hsome hm3, hnd_ne_B (by dsimp; omega) hd1, hnd_ne_B (by dsimp; omega) hd0,
        hnd_ne_B (by dsimp; omega) hd2, hnone_of_ne hneB_m2 hhit hm0, hnone_of_ne hneB_m2 hhit hm2,
        hp0', hp1', hp2', hsome hp3, hsafe.mono hc₂ hext, hdocs1'⟩
  · have hup : upgradeLambda j2 sp = sp := by unfold upgradeLambda; split_ifs <;> simp [hk]
    rw [hup]; left; rw [SpecialConfig.valid_LP2_iff hk] at hsp ⊢
    rw [SpecialConfig.hitsCase1_LP2_iff hk] at hnh
    obtain ⟨hb, x, y, hxy, h0, h2, h3, h1, hemp, hm1, hm3, hd1, hd0, hd2, hne3, hcol2,
      hp0, hp1, hp2, hp3, hsafe, hdocs1⟩ := hsp
    have hneB_p1 : (sp.col : ℤ) + 1 ≠ (vB.2 : ℤ) := fun eq ↦ hnh (Or.inl eq.symm)
    have hneB_0 : (sp.col : ℤ) ≠ (vB.2 : ℤ) := fun eq ↦ hnh (Or.inr (Or.inl eq.symm))
    have hneB_m1 : (sp.col : ℤ) - 1 ≠ (vB.2 : ℤ) := fun eq ↦ hnh (Or.inr (Or.inr (Or.inl eq.symm)))
    have hneB_m2 : (sp.col : ℤ) - 2 ≠ (vB.2 : ℤ) := fun eq ↦
      not_colEmpty_of_colAt_eq_some hm1 (eq.symm ▸ hB_emp)
    have hneA_0 : (sp.col : ℤ) ≠ (j2 : ℤ) := hne_j2_step true (not_colEmpty_of_colAt_eq_some hp3)
    have hneA_p1 : (sp.col : ℤ) + 1 ≠ (j2 : ℤ) := hne_j2_neg_step true
      (by simp only [stepDir_true, add_sub_cancel_right]; exact not_colEmpty_of_colAt_eq_some h0)
    have hneA_m1 : (sp.col : ℤ) - 1 ≠ (j2 : ℤ) := fun eq ↦
      not_colEmpty_of_colAt_eq_some h1j2 (eq ▸ hemp)
    have hneA_m2 : (sp.col : ℤ) - 2 ≠ (j2 : ℤ) := hne_j2_neg_step true
      (by simp only [stepDir_true, show (sp.col : ℤ) - 2 - 1 = (sp.col : ℤ) - 3 by omega]
          exact hne3)
    have h1' := hnone_of_ne hneB_0 hneA_0 h1
    have hp0' := hnone_of_ne hneB_p1 hneA_p1 hp0
    have hp1' := hnone_of_ne hneB_p1 hneA_p1 hp1
    have hp2' := hnone_of_ne hneB_p1 hneA_p1 hp2
    have hns1 : ¬ IsSafeVertex c₂ (flipRow sp.hflip 1, ⟨sp.col + 1, by omega⟩) :=
      not_isSafeVertex_flip1_of_three_none (by dsimp; omega) (by dsimp; omega)
        (by simpa [Nat.cast_add] using hp1')
        (Or.inr (Or.inr ⟨by simpa [Nat.cast_add] using hp0',
          by simpa [Nat.cast_add] using hp2',
          by rwa [show ((⟨sp.col + 1, by omega⟩ : Fin n) : ℤ) - 1 = (sp.col : ℤ) by dsimp; omega]⟩))
    exact ⟨hb, x, y, hxy, hsome h0, hsome h2, hsome h3, h1', hemp_of_ne hneB_m1 hneA_m1 hemp,
      hsome hm1, hsome hm3, hnd_ne_B (by dsimp; omega) hd1, hnd_ne_B (by dsimp; omega) hd0,
      hnd_ne_B (by dsimp; omega) hd2, hne_col_of_ne hne3,
      hcol2.imp
        (fun ⟨hm0, e', hea, hm2⟩ ↦ ⟨hnone_of_ne hneB_m2 hneA_m2 hm0, e', hea, hsome hm2⟩)
        (fun ⟨hm2, e', hea, hm0⟩ ↦ ⟨hnone_of_ne hneB_m2 hneA_m2 hm2, e', hea, hsome hm0⟩),
      hp0', hp1', hp2', hsome hp3, hsafe.mono hc₂ hext,
      hdocs1.imp (fun hd ↦ hdocs₁_clean _ _ ((cleanDocs_eq_some_iff ..).mpr ⟨hns1, hd⟩))
        (fun hd ↦ hdocs₁_clean _ _ ((cleanDocs_eq_some_iff ..).mpr ⟨hns1, hd⟩))⟩

/-- **Case $3\alpha 5$**: Bob colors `(r3, vB.2)` with `aB ≠ a` and column `j2 + 1` is empty; Alice
colors `(r2, j2)` with `aB`, assigning doctors `(r0, vB.2)` and `(r2, vB.2)` to `(r1, vB.2)` and
upgrading any `.L`/`.LP` configuration at `j2 + 2` to `.L2`/`.LP2`. -/
private lemma step_case3_alpha5 {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n}
    {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB : Fin 4 × Fin n} {aB : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hnb : ¬ InBlock c vB.2) (hnoSpec : ∀ sp ∈ specials, ¬ sp.HitsCase1 c vB)
    {j j2 : Fin n} {hf : Bool} {a : Fin 4}
    (hstepL : (j : ℤ) + 1 = (vB.2 : ℤ)) (hstepR : (vB.2 : ℤ) + 1 = (j2 : ℤ))
    (hem_j3 : ColEmpty c ((j2 : ℤ) + 1)) (h0j : colAt c (flipRow hf 0) j = some a)
    (h0j2 : colAt c (flipRow hf 0) j2 = none) (h1j2 : colAt c (flipRow hf 1) j2 = some a)
    (h2j2 : colAt c (flipRow hf 2) j2 = none) (h3j2 : colAt c (flipRow hf 3) j2 = some a)
    (hnd0_j2 : ¬ IsDoctor docs (flipRow hf 0, j2)) (hnd2_j2 : ¬ IsDoctor docs (flipRow hf 2, j2))
    (hrow : vB.1 = flipRow hf 3) (haB_ne : aB ≠ a) :
    AliceRestores (Function.update c vB (some aB)) := by
  classical
  have hB_emp : ColEmpty c vB.2 := by by_contra hne; exact hnb (Or.inl hne)
  have hB_ne_j2 : vB.2 ≠ j2 := fun q ↦ by
    have := congrArg (fun k : Fin n ↦ (k : ℤ)) q; omega
  have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
      (Function.update c vB (some aB)) (flipRow hf 2, j2) aB := by
    refine isLegalColorMove_flip2 hf true ?_ ?_ ?_ ?_ ?_
    · rw [colAt_update_of_col_ne _ (by omega)]; exact h2j2
    · rw [colAt_update_of_col_ne _ (by omega), h1j2]; simp [haB_ne.symm]
    · rw [colAt_update_of_col_ne _ (by omega), h3j2]; simp [haB_ne.symm]
    · rw [stepDir_true, show (j2 : ℤ) - 1 = (vB.2 : ℤ) by omega,
        colAt_update_of_row_ne _ (by rw [hrow]; exact flipRow_ne_of_ne hf (by decide))]
      exact colAt_ne_some_empty_a hB_emp _ _
    · rw [stepDir_true, colAt_update_of_col_ne _ (by omega)]
      exact colAt_ne_some_empty_a hem_j3 _ _
  let vA : Fin 4 × Fin n := (flipRow hf 2, j2)
  let c₂ := Function.update (Function.update c vB (some aB)) vA (some aB)
  let docs₀ := cleanDocs c₂ docs
  let docs₁ := assignDoctorIfUnsafe c₂ docs₀ (flipRow hf 1, vB.2)
    (flipRow hf 0, vB.2) (flipRow hf 2, vB.2)
  have h3B_c₂ : colAt c₂ (flipRow hf 3) vB.2 = some aB := by
    rw [← hrow]; exact colAt_two_self_B c (fun q ↦ hB_ne_j2 (Prod.mk.inj q).2) aB aB
  have h0B_c₂ : colAt c₂ (flipRow hf 0) vB.2 = none := by
    rw [colAt_two_of_ne c
      (fun q ↦ flipRow_ne_of_ne hf (by decide) ((Prod.mk.inj q).1.trans hrow))
      (fun q ↦ hB_ne_j2 (Fin.ext (by have := (Prod.mk.inj q).2; dsimp [vA] at this; omega)))]
    exact hB_emp _
  have h2B_c₂ : colAt c₂ (flipRow hf 2) vB.2 = none := by
    rw [colAt_two_of_ne c
      (fun q ↦ flipRow_ne_of_ne hf (by decide) ((Prod.mk.inj q).1.trans hrow))
      (fun q ↦ hB_ne_j2 (Fin.ext (by have := (Prod.mk.inj q).2; dsimp [vA] at this; omega)))]
    exact hB_emp _
  have h2j2_c₂ : colAt c₂ (flipRow hf 2) j2 = some aB := colAt_two_self_A c vB vA aB aB
  have h0j2_c₂ : colAt c₂ (flipRow hf 0) j2 = none := by
    rw [colAt_two_of_ne c
      (fun q ↦ hB_ne_j2.symm (Fin.ext (by have := (Prod.mk.inj q).2; omega)))
      (fun q ↦ flipRow_ne_of_ne hf (by decide) (Prod.mk.inj q).1)]; exact h0j2
  have h1j2_c₂ : colAt c₂ (flipRow hf 1) j2 = some a := by
    rw [colAt_two_of_ne c
      (fun q ↦ hB_ne_j2.symm (Fin.ext (by have := (Prod.mk.inj q).2; omega)))
      (fun q ↦ flipRow_ne_of_ne hf (by decide) (Prod.mk.inj q).1)]; exact h1j2
  have h3j2_c₂ : colAt c₂ (flipRow hf 3) j2 = some a := by
    rw [colAt_two_of_ne c
      (fun q ↦ hB_ne_j2.symm (Fin.ext (by have := (Prod.mk.inj q).2; omega)))
      (fun q ↦ flipRow_ne_of_ne hf (by decide) (Prod.mk.inj q).1)]; exact h3j2
  have hsafe_2B : IsSafeVertex c₂ (flipRow hf 2, vB.2) :=
    isSafeVertex_of_flip_corner_pos (r₁ := 2) (r₂ := 3) (isRight := true)
      (by rw [pathGraph_adj]; decide) h3B_c₂ (by rw [stepDir_true, hstepR]; exact h2j2_c₂)
  have hvd₀ := validDoctorMap_cleanDocs_case3 h hB hnb hA (Or.inl hnd2_j2)
  have hvd₁ : ValidDoctorMap c₂ docs₁ := assignDoctorIfUnsafe_valid hvd₀
    (fun q ↦ flipRow_ne_of_ne hf (by decide) (Prod.mk.inj q).1)
    (boxProd_adj_left.mpr (adj_flipRow_01 hf).symm)
    (boxProd_adj_left.mpr (adj_flipRow_12 hf))
    ((colAt_fin c₂ _ _).symm.trans h0B_c₂) ((colAt_fin c₂ _ _).symm.trans h2B_c₂)
    (isSafeVertex_of_flip_row c₂ hf vB.2 (Or.inl rfl)) hsafe_2B
    (fun hd ↦ h.not_isDoctor_of_not_inBlock (v := (flipRow hf 0, vB.2)) hnb
      (isDoctor_cleanDocs_imp hd))
    (fun hd ↦ h.not_isDoctor_of_not_inBlock (v := (flipRow hf 2, vB.2)) hnb
      (isDoctor_cleanDocs_imp hd))
  have hclean : ∀ v x, docs₀ v = some x → docs₁ v = some x :=
    fun v x hx ↦ assignDoctorIfUnsafe_mono
      (cleanDocs_eq_none_of_not_inBlock h (v := (flipRow hf 1, vB.2)) hnb) hx
  have hnew_doc : ∀ v, IsDoctor docs₁ v → IsDoctor docs v ∨ v.2 = vB.2 := fun v hv ↦ by
    rcases assignDoctorIfUnsafe_isDoctor_imp hv with h0 | rfl | rfl
    · exact Or.inl (isDoctor_cleanDocs_imp h0)
    · exact Or.inr rfl
    · exact Or.inr rfl
  let specials₁ := (specials.map (upgradeLambda j2)).filter
    fun sp ↦ decide (sp.Valid c₂ docs₁ ∨ DeltaDissolvable c₂ docs₁ sp)
  have hspecs₁ : ∀ sp ∈ specials₁, sp.Valid c₂ docs₁ ∨ DeltaDissolvable c₂ docs₁ sp :=
    fun sp hm ↦ of_decide_eq_true (List.mem_filter.mp hm).2
  have hsick_cov : ∀ v, IsSickVertex specials v →
      IsSafeVertex c₂ v ∨ IsSoundVertex docs₁ v ∨ IsSickVertex specials₁ v := by
    rintro v ⟨sp, hm, hsc⟩
    rcases specialConfig_valid_or_upgrade_alpha5 h hB hnb hnoSpec hstepL hstepR hem_j3 h0j2 h1j2
        h2j2 haB_ne hA hclean hnew_doc hm with hval | ⟨hkD, hdis | ⟨w, hw, hdone⟩⟩
    · refine Or.inr (Or.inr ⟨upgradeLambda j2 sp, List.mem_filter.mpr
        ⟨List.mem_map_of_mem hm, decide_eq_true (Or.inl hval)⟩, ?_⟩)
      rw [upgradeLambda_sickCoord, hsc]
    · have hupD : upgradeLambda j2 sp = sp := by unfold upgradeLambda; split_ifs <;> simp [hkD]
      exact Or.inr (Or.inr ⟨sp, List.mem_filter.mpr
        ⟨hupD ▸ List.mem_map_of_mem hm, decide_eq_true (Or.inr hdis)⟩, hsc⟩)
    · have hvw : v = w := by
        rw [hsc] at hw; rcases Prod.mk.inj hw with ⟨h1, h2⟩; exact Prod.ext h1 (Fin.ext (by omega))
      exact hdone.imp (fun hs ↦ hvw ▸ hs) (fun hsd ↦ Or.inl (hvw ▸ hsd))
  have hlam_cov : ∀ sp ∈ specials, sp.kind.IsLambda → ColEmpty c₂ ((sp.col : ℤ) - 1) →
      ∃ sp' ∈ specials₁, sp'.kind.IsLambda ∧ sp'.col = sp.col := by
    intro sp hm hlam _
    rcases specialConfig_valid_or_upgrade_alpha5 h hB hnb hnoSpec hstepL hstepR hem_j3 h0j2 h1j2
        h2j2 haB_ne hA hclean hnew_doc hm with hval | ⟨hkD, _⟩
    · exact ⟨upgradeLambda j2 sp, List.mem_filter.mpr
        ⟨List.mem_map_of_mem hm, decide_eq_true (Or.inl hval)⟩,
        upgradeLambda_isLambda hlam, upgradeLambda_col j2 sp⟩
    · rw [hkD] at hlam; exact absurd hlam SpecialKind.isLambda_D
  have hnb_B : IsNonBorderCol c₂ vB.2 := isNonBorderCol_of_step true
    (by rw [stepDir_true, hstepR]; exact not_colEmpty_of_colAt_eq_some h1j2_c₂)
    (not_colEmpty_of_two_moves hB hA
      (by rw [stepDir_true, show (vB.2 : ℤ) - 1 = (j : ℤ) by omega]
          exact not_colEmpty_of_colAt_eq_some h0j))
  have hp_ok := assignDoctorIfUnsafe_safe_or_sound c₂ docs₀
    (flipRow hf 1, vB.2) (flipRow hf 0, vB.2) (flipRow hf 2, vB.2)
  have hnew_B : ∀ r : Fin 4, IsSafeVertex c₂ (r, vB.2) ∨
      IsSoundVertex docs₁ (r, vB.2) ∨ IsSickVertex specials₁ (r, vB.2) :=
    fun r ↦ by
      rw [← flipRow_flipRow hf r]; generalize flipRow hf r = q; fin_cases q
      · exact Or.inl (isSafeVertex_of_flip_row c₂ hf vB.2 (Or.inl rfl))
      · exact hp_ok.imp id Or.inl
      · exact Or.inl hsafe_2B
      · exact Or.inl (isSafeVertex_of_flip_row c₂ hf vB.2 (Or.inr rfl))
  have hnew_j2 : ∀ r : Fin 4,
      IsSafeVertex c₂ (r, j2) ∨ IsSoundVertex docs₁ (r, j2) ∨ IsSickVertex specials₁ (r, j2) :=
    fun r ↦ Or.inl (isSafe_col_of_flip_mid hf j2
      (isSafe_of_colAt_a h1j2_c₂) (isSafe_of_colAt_a h2j2_c₂) r)
  have hright_j2 : IsRightBorder c₂ j2 → HasValidBorderConfig c₂ docs₁ j2 true := fun _ ↦
    Or.inl ⟨!hf, a, by rwa [flipRow_not_0], by rwa [flipRow_not_2],
      fun hd ↦ (hnew_doc _ hd).elim (by rw [flipRow_not_1]; exact hnd2_j2)
        (fun eq ↦ hB_ne_j2 eq.symm),
      fun hd ↦ (hnew_doc _ hd).elim (by rw [flipRow_not_3]; exact hnd0_j2)
        (fun eq ↦ hB_ne_j2 eq.symm),
      fun _ _ h3 ↦ by rw [flipRow_not_3, h0j2_c₂] at h3; cases h3⟩
  have hnot_left_j2 : ¬ IsLeftBorder c₂ j2 := fun hl ↦
    not_colEmpty_of_colAt_eq_some h3B_c₂
      (by rw [show (vB.2 : ℤ) = (j2 : ℤ) - 1 by omega]; exact hl.2.2)
  refine aliceRestores_case3_raw h hB hnb hA hvd₁ ?_ hclean
    (fun v hv ↦ (hnew_doc v hv).imp id Or.inr) hspecs₁ hsick_cov hlam_cov ?_
    hnew_B hnew_j2
    (fun hr ↦ False.elim (hnb_B.not_isRightBorder hr))
    (fun hl ↦ False.elim (hnb_B.not_isLeftBorder hl))
    hright_j2 (fun hl ↦ False.elim (hnot_left_j2 hl))
  · intro v hv
    rcases assignDoctorIfUnsafe_isSound_imp hv with h0 | rfl
    · obtain ⟨⟨x₁, x₂⟩, hx⟩ := Option.isSome_iff_exists.mp h0
      exact (h.sound_inBlock (by simp [((cleanDocs_eq_some_iff ..).mp hx).2])).mono
        (fun _ _ hu ↦ ext_of_two_moves hB hA hu)
    · exact Or.inl (not_colEmpty_of_colAt_eq_some h3B_c₂)
  · intro k isR hkB _ hgam heq
    obtain ⟨_, hf', a', h0k, _⟩ := hgam
    cases isR
    · simp only [stepDir_false, sub_neg_eq_add] at heq
      exact not_colEmpty_of_colAt_eq_some h0k (by rwa [show (k : ℤ) = (vB.2 : ℤ) by omega])
    · simp only [stepDir_true] at heq
      exact not_colEmpty_of_colAt_eq_some h0k (by rwa [show (k : ℤ) = (j2 : ℤ) + 1 by omega])

end Alpha5Upgrade

/-! ### 2. Case $3\alpha$ (Separating Two $\alpha$-Borders) -/

section Case3Alpha

/-- **Case $3\alpha$** (`arXiv:2412.17668v1`, Section 3): Bob colors a vertex `vB` in an empty
column separating two $\alpha$-borders `j` and `j2` (neither in $\beta, \gamma, \delta, \pi$ on
the left border `j2`, nor triggering a $\Lambda$-family Case 1 configuration); covers middle-row
responses and subcases $3\alpha 1$–$3\alpha 6$. -/
theorem step_case3_alpha {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n}
    {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB : Fin 4 × Fin n} {aB : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hnb : ¬ InBlock c vB.2) (hnoSpec : ∀ sp ∈ specials, ¬ sp.HitsCase1 c vB)
    {j j2 : Fin n} (hstepL : (j : ℤ) + 1 = (vB.2 : ℤ))
    (hstepR : (vB.2 : ℤ) + 1 = (j2 : ℤ))
    (halphaL : IsAlphaBorder c docs j) (halphaR : IsAlphaBorder c docs j2)
    (hnbetaR : ¬ IsBetaBorder c j2 false) (hngamR : ¬ IsGammaBorder c docs j2 false)
    (hndelR : ¬ IsDeltaBorder c j2 false) (hnpiR : ¬ IsPiBorder c j2 false) :
    AliceRestores (Function.update c vB (some aB)) := by
  have hB_emp : ColEmpty c vB.2 := by by_contra hne; exact hnb (Or.inl hne)
  obtain ⟨hfL, c1, hL0, hL2, _, _, _⟩ := halphaL
  have hj2_ne : ¬ ColEmpty c j2 := by
    obtain ⟨hf', a', h0', _⟩ := halphaR; exact not_colEmpty_of_colAt_eq_some h0'
  have hlb_j2 : IsLeftBorder c j2 :=
    ⟨Or.inl hj2_ne, by omega, by rwa [show (j2 : ℤ) - 1 = (vB.2 : ℤ) by omega]⟩
  have hno_lam : ¬ ∃ sp ∈ specials, sp.kind.IsLambda ∧ sp.col = j2.val := by
    rintro ⟨sp, hm, hlam, hcol⟩
    have hnh := hnoSpec sp hm
    have hv_eq : (vB.2 : ℤ) = (sp.col : ℤ) - 1 := by omega
    cases hk : sp.kind <;> rw [hk] at hlam
    · exact SpecialKind.isLambda_D hlam
    · exact SpecialKind.isLambda_DP hlam
    · exact SpecialKind.isLambda_DP2 hlam
    · exact hnh ((SpecialConfig.hitsCase1_L_iff hk).mpr (Or.inr (Or.inl hv_eq)))
    · exact hnh ((SpecialConfig.hitsCase1_L2_iff hk).mpr (Or.inr (Or.inl hv_eq)))
    · exact hnh ((SpecialConfig.hitsCase1_LP_iff hk).mpr (Or.inr (Or.inr (Or.inl hv_eq))))
    · exact hnh ((SpecialConfig.hitsCase1_LP2_iff hk).mpr (Or.inr (Or.inr (Or.inl hv_eq))))
  have htwo := (((((h.leftBorder_prop5 hlb_j2).resolve_left hnbetaR).resolve_left
    hngamR).resolve_left hndelR).resolve_left hnpiR).resolve_left hno_lam
  obtain ⟨hf0, a, hR0', hR2', hR1', hR3', hnd1', hnd3'⟩ := htwo
  let hf := !hf0
  have h0j2 : colAt c (flipRow hf 0) j2 = none := by
    rwa [show flipRow hf 0 = flipRow hf0 3 from flipRow_not_0 hf0]
  have h1j2 : colAt c (flipRow hf 1) j2 = some a := by
    rwa [show flipRow hf 1 = flipRow hf0 2 from flipRow_not_1 hf0]
  have h2j2 : colAt c (flipRow hf 2) j2 = none := by
    rwa [show flipRow hf 2 = flipRow hf0 1 from flipRow_not_2 hf0]
  have h3j2 : colAt c (flipRow hf 3) j2 = some a := by
    rwa [show flipRow hf 3 = flipRow hf0 0 from flipRow_not_3 hf0]
  have hnd0_j2 : ¬ IsDoctor docs (flipRow hf 0, j2) := by
    rwa [show flipRow hf 0 = flipRow hf0 3 from flipRow_not_0 hf0]
  have hnd2_j2 : ¬ IsDoctor docs (flipRow hf 2, j2) := by
    rwa [show flipRow hf 2 = flipRow hf0 1 from flipRow_not_2 hf0]
  have hprev_ne : ¬ ColEmpty c ((vB.2 : ℤ) - stepDir true) := by
    rw [stepDir_true, show (vB.2 : ℤ) - 1 = (j : ℤ) by omega]
    exact not_colEmpty_of_colAt_eq_some hL0
  have hnext_ne : ¬ ColEmpty c ((vB.2 : ℤ) + stepDir true) := by
    rw [stepDir_true, hstepR]; exact hj2_ne
  have hstepL' : (j : ℤ) + stepDir true = (vB.2 : ℤ) := by simpa [stepDir_true] using hstepL
  have hstepR' : (j2 : ℤ) + stepDir false = (vB.2 : ℤ) := by simp [stepDir_false]; omega
  rcases flipRow_cases_a hf vB.1 with hrow | hrow | hrow | hrow
  swap; · exact aliceRestores_merge_mid_row h hf true hB hnb hnoSpec hprev_ne hnext_ne (Or.inl hrow)
  swap; · exact aliceRestores_merge_mid_row h hf true hB hnb hnoSpec hprev_ne hnext_ne (Or.inr hrow)
  all_goals
    by_cases hpar : hfL = !hf
    · -- Case 3α1: `(r1, j) = (r3, j) = some c1`; Alice colors `(r2, vB.2)` with `c1`
      subst hpar
      have h3j : colAt c (flipRow hf 3) j = some c1 := by rwa [flipRow_not_0] at hL0
      have h1j : colAt c (flipRow hf 1) j = some c1 := by rwa [flipRow_not_2] at hL2
      have h2j_ne : colAt c (flipRow hf 2) j ≠ some c1 :=
        colAt_adj_vert_ne h.proper (adj_flipRow_12 hf) h1j
      have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
          (Function.update c vB (some aB)) (flipRow hf 2, vB.2) c1 := by
        refine isLegalColorMove_flip2 hf true ?_ ?_ ?_ ?_ ?_
        · rw [colAt_update_of_row_ne _ (by rw [hrow]; exact flipRow_ne_of_ne hf (by decide))]
          exact hB_emp _
        · rw [colAt_update_of_row_ne _ (by rw [hrow]; exact flipRow_ne_of_ne hf (by decide))]
          exact colAt_ne_some_empty_a hB_emp _ _
        · first
          | (rw [colAt_update_of_row_ne _ (by rw [hrow]; exact flipRow_ne_of_ne hf (by decide))]
             exact colAt_ne_some_empty_a hB_emp _ _)
          | (have haB_ne : aB ≠ c1 := ne_of_legal_horiz_step hB hrow hstepL' h3j
             rw [colAt_update]; simp [hrow, haB_ne])
        · rw [stepDir_true, colAt_update_of_col_ne _ (by omega),
            show (vB.2 : ℤ) - 1 = (j : ℤ) by omega]; exact h2j_ne
        · rw [stepDir_true, colAt_update_of_col_ne _ (by omega), hstepR, h2j2]; simp
      let c₂ := Function.update (Function.update c vB (some aB)) (flipRow hf 2, vB.2) (some c1)
      have h2B_c₂ : colAt c₂ (flipRow hf 2) vB.2 = some c1 :=
        colAt_two_self_A c vB (flipRow hf 2, vB.2) aB c1
      have h1j_c₂ : colAt c₂ (flipRow hf 1) ((vB.2 : ℤ) - stepDir true) = some c1 := by
        rw [stepDir_true, colAt_two_of_col_ne c (by omega) (by omega),
          show (vB.2 : ℤ) - 1 = (j : ℤ) by omega]; exact h1j
      exact aliceRestores_sameCol_merge_clean h hB hnb hnoSpec hA hprev_ne hnext_ne
        (isSafeVertex_of_flip_corner_neg (r₁ := 1) (r₂ := 2) (isRight := true)
          (by rw [pathGraph_adj]; decide) h2B_c₂ h1j_c₂)
        (isSafe_of_colAt_a h2B_c₂)
    · have hfl_eq : hfL = hf := by cases hfL <;> cases hf0 <;> simp [hf] at hpar ⊢
      subst hfl_eq
      by_cases hc1 : c1 = a
      · subst hc1
        first
        | -- Case 3α3: `vB = (r0, vB.2)` with `aB ≠ c1`; Alice colors `(r2, vB.2)` with `aB`
          (have haB_ne : aB ≠ c1 := ne_of_legal_horiz_step hB hrow hstepL' hL0
           have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
               (Function.update c vB (some aB)) (flipRow hf 2, vB.2) aB := by
             refine isLegalColorMove_flip2 hf true ?_ ?_ ?_ ?_ ?_
             · rw [colAt_update_of_row_ne _ (by rw [hrow]; exact flipRow_ne_of_ne hf (by decide))]
               exact hB_emp _
             · rw [colAt_update_of_row_ne _ (by rw [hrow]; exact flipRow_ne_of_ne hf (by decide))]
               exact colAt_ne_some_empty_a hB_emp _ _
             · rw [colAt_update_of_row_ne _ (by rw [hrow]; exact flipRow_ne_of_ne hf (by decide))]
               exact colAt_ne_some_empty_a hB_emp _ _
             · rw [stepDir_true, colAt_update_of_col_ne _ (by omega),
                 show (vB.2 : ℤ) - 1 = (j : ℤ) by omega, hL2]; simp [haB_ne.symm]
             · rw [stepDir_true, colAt_update_of_col_ne _ (by omega), hstepR, h2j2]; simp
           let c₂ := Function.update (Function.update c vB (some aB)) (flipRow hf 2, vB.2) (some aB)
           have h0B_c₂ : colAt c₂ (flipRow hf 0) vB.2 = some aB := by
             rw [← hrow]; exact colAt_two_self_B c
               (fun q ↦ flipRow_ne_of_ne hf (by decide) (hrow.symm.trans (Prod.mk.inj q).1)) aB aB
           have h2B_c₂ : colAt c₂ (flipRow hf 2) vB.2 = some aB :=
             colAt_two_self_A c vB (flipRow hf 2, vB.2) aB aB
           exact aliceRestores_sameCol_merge_clean h hB hnb hnoSpec hA hprev_ne hnext_ne
             (isSafeVertex_of_flip_vert h0B_c₂ h2B_c₂) (isSafe_of_colAt_a h2B_c₂))
        | -- Bob colors `vB = (r3, vB.2)` with `aB ≠ c1`: Cases 3α4, 3α5, 3α6
          (have haB_ne : aB ≠ c1 := ne_of_legal_horiz_step hB hrow hstepR' h3j2
           by_cases h1j_eq : colAt c (flipRow hf 1) j = some aB
           · by_cases hem_j3 : ColEmpty c ((j2 : ℤ) + 1)
             · -- Case 3α5: column `j2 + 1` empty
               exact step_case3_alpha5 h hB hnb hnoSpec hstepL hstepR hem_j3 hL0
                 h0j2 h1j2 h2j2 h3j2 hnd0_j2 hnd2_j2 hrow haB_ne
             · -- Case 3α6: column `j2 + 1` nonempty; Alice colors `(r0, vB.2)` with `aB`
               have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
                   (Function.update c vB (some aB)) (flipRow hf 0, vB.2) aB := by
                 refine isLegalColorMove_flip0 hf true ?_ ?_ ?_ ?_
                 · rw [colAt_update_of_row_ne _
                     (by rw [hrow]; exact flipRow_ne_of_ne hf (by decide))]
                   exact hB_emp _
                 · rw [colAt_update_of_row_ne _
                     (by rw [hrow]; exact flipRow_ne_of_ne hf (by decide))]
                   exact colAt_ne_some_empty_a hB_emp _ _
                 · rw [stepDir_true, colAt_update_of_col_ne _ (by omega),
                     show (vB.2 : ℤ) - 1 = (j : ℤ) by omega, hL0]; simp [haB_ne.symm]
                 · rw [stepDir_true, colAt_update_of_col_ne _ (by omega), hstepR, h0j2]; simp
               let c₂ := Function.update (Function.update c vB (some aB))
                 (flipRow hf 0, vB.2) (some aB)
               have h0B_c₂ : colAt c₂ (flipRow hf 0) vB.2 = some aB :=
                 colAt_two_self_A c vB (flipRow hf 0, vB.2) aB aB
               have h1B_c₂ : colAt c₂ (flipRow hf 1) vB.2 = none := by
                 rw [colAt_two_of_ne c
                   (fun q ↦ flipRow_ne_of_ne hf (by decide) ((Prod.mk.inj q).1.trans hrow))
                   (fun q ↦ flipRow_ne_of_ne hf (by decide) (Prod.mk.inj q).1)]; exact hB_emp _
               have h1j_c₂ : colAt c₂ (flipRow hf 1) ((vB.2 : ℤ) - stepDir true) = some aB := by
                 rw [stepDir_true, colAt_two_of_col_ne c (by omega) (by omega),
                   show (vB.2 : ℤ) - 1 = (j : ℤ) by omega]; exact h1j_eq
               have h1j2_c₂ : colAt c₂ (flipRow hf 1) j2 = some c1 := by
                 rw [colAt_two_of_col_ne c (by omega) (by omega)]; exact h1j2
               have h2j2_c₂ : colAt c₂ (flipRow hf 2) j2 = none := by
                 rw [colAt_two_of_col_ne c (by omega) (by omega)]; exact h2j2
               have h3j2_c₂ : colAt c₂ (flipRow hf 3) j2 = some c1 := by
                 rw [colAt_two_of_col_ne c (by omega) (by omega)]; exact h3j2
               have hsafe_1B : IsSafeVertex c₂ (flipRow hf 1, vB.2) :=
                 isSafeVertex_of_flip_corner_neg (r₁ := 1) (r₂ := 0) (isRight := true)
                   (by rw [pathGraph_adj]; decide) h0B_c₂ h1j_c₂
               have hsafe_2j2 : IsSafeVertex c₂ (flipRow hf 2, j2) :=
                 isSafeVertex_of_flip_vert_two h1j2_c₂ h3j2_c₂
               have hnb_B : IsNonBorderCol c₂ vB.2 := isNonBorderCol_of_step true
                 (not_colEmpty_of_two_moves hB hA hnext_ne)
                 (not_colEmpty_of_two_moves hB hA hprev_ne)
               have hnb_j2 : IsNonBorderCol c₂ j2 := isNonBorderCol_of_step true
                 (not_colEmpty_of_two_moves hB hA (by simpa [stepDir_true] using hem_j3))
                 (by rw [stepDir_true, show (j2 : ℤ) - 1 = (vB.2 : ℤ) by omega]
                     exact not_colEmpty_of_colAt_eq_some h0B_c₂)
               have hnew_B : ∀ r : Fin 4,
                   IsSafeVertex c₂ (r, vB.2) ∨ (r, vB.2) = (flipRow hf 2, vB.2) := by
                 intro r; rw [← flipRow_flipRow hf r]; generalize flipRow hf r = q; fin_cases q
                 · exact Or.inl (isSafeVertex_of_flip_row c₂ hf vB.2 (Or.inl rfl))
                 · exact Or.inl hsafe_1B
                 · exact Or.inr rfl
                 · exact Or.inl (isSafeVertex_of_flip_row c₂ hf vB.2 (Or.inr rfl))
               exact aliceRestores_case3_add1 h hB hnb hnoSpec hA (Or.inl ⟨hB_emp, Or.inl rfl⟩)
                 (Or.inl (h.not_isDoctor_of_not_inBlock (v := (flipRow hf 0, vB.2)) hnb))
                 (cleanDocs_eq_none_of_not_inBlock h (v := (flipRow hf 2, vB.2)) hnb)
                 (Or.inl (not_colEmpty_of_colAt_eq_some h0B_c₂))
                 (fun q ↦ by have := congrArg (fun k : Fin n ↦ (k : ℤ)) (Prod.mk.inj q).2; omega)
                 (boxProd_adj_left.mpr (adj_flipRow_12 hf).symm)
                 (grid_adj_horiz_step (flipRow hf 2) (isRight := true)
                   (by simpa [stepDir_true] using hstepR))
                 ((colAt_fin c₂ _ _).symm.trans h1B_c₂)
                 ((colAt_fin c₂ _ _).symm.trans h2j2_c₂)
                 hsafe_1B hsafe_2j2
                 (fun hd ↦ h.not_isDoctor_of_not_inBlock (v := (flipRow hf 1, vB.2)) hnb
                   (isDoctor_cleanDocs_imp hd))
                 (fun hd ↦ hnd2_j2 (isDoctor_cleanDocs_imp hd))
                 ⟨Or.inr rfl, Or.inl hB_emp⟩
                 ⟨Or.inl hnb_j2, Or.inr (Or.inr ⟨by rwa [show (j2 : ℤ) - 1 = (vB.2 : ℤ) by omega],
                   hem_j3⟩)⟩
                 hnew_B hnew_B
                 (fun hr ↦ False.elim (hnb_B.not_isRightBorder hr))
                 (fun hl ↦ False.elim (hnb_B.not_isLeftBorder hl))
                 (fun hr ↦ False.elim (hnb_B.not_isRightBorder hr))
                 (fun hl ↦ False.elim (hnb_B.not_isLeftBorder hl))
           · -- Case 3α4: `(r1, j) ≠ some aB`; Alice colors `(r1, vB.2)` with `aB`
             have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
                 (Function.update c vB (some aB)) (flipRow hf 1, vB.2) aB := by
               refine isLegalColorMove_flip1 hf true ?_ ?_ ?_ ?_ ?_
               · rw [colAt_update_of_row_ne _ (by rw [hrow]; exact flipRow_ne_of_ne hf (by decide))]
                 exact hB_emp _
               · rw [colAt_update_of_row_ne _ (by rw [hrow]; exact flipRow_ne_of_ne hf (by decide))]
                 exact colAt_ne_some_empty_a hB_emp _ _
               · rw [colAt_update_of_row_ne _ (by rw [hrow]; exact flipRow_ne_of_ne hf (by decide))]
                 exact colAt_ne_some_empty_a hB_emp _ _
               · rw [stepDir_true, colAt_update_of_col_ne _ (by omega),
                   show (vB.2 : ℤ) - 1 = (j : ℤ) by omega]; exact h1j_eq
               · rw [stepDir_true, colAt_update_of_col_ne _ (by omega), hstepR, h1j2]
                 simp [haB_ne.symm]
             let c₂ := Function.update (Function.update c vB (some aB))
               (flipRow hf 1, vB.2) (some aB)
             have h1B_c₂ : colAt c₂ (flipRow hf 1) vB.2 = some aB :=
               colAt_two_self_A c vB (flipRow hf 1, vB.2) aB aB
             have h3B_c₂ : colAt c₂ (flipRow hf 3) vB.2 = some aB := by
               rw [← hrow]; exact colAt_two_self_B c
                 (fun q ↦ flipRow_ne_of_ne hf (by decide) (hrow.symm.trans (Prod.mk.inj q).1))
                 aB aB
             exact aliceRestores_sameCol_merge_clean h hB hnb hnoSpec hA hprev_ne hnext_ne
               (isSafe_of_colAt_a h1B_c₂) (isSafeVertex_of_flip_vert_two h1B_c₂ h3B_c₂))
      · -- Case 3α2: `c1 ≠ a`; Alice colors `(r1, vB.2)` with `c1`
        have h1j_ne : colAt c (flipRow hf 1) j ≠ some c1 :=
          colAt_adj_vert_ne h.proper (adj_flipRow_01 hf) hL0
        have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
            (Function.update c vB (some aB)) (flipRow hf 1, vB.2) c1 := by
          refine isLegalColorMove_flip1 hf true ?_ ?_ ?_ ?_ ?_
          · rw [colAt_update_of_row_ne _ (by rw [hrow]; exact flipRow_ne_of_ne hf (by decide))]
            exact hB_emp _
          · first
            | (have haB_ne : aB ≠ c1 := ne_of_legal_horiz_step hB hrow hstepL' hL0
               rw [colAt_update]; simp [hrow, haB_ne])
            | (rw [colAt_update_of_row_ne _ (by rw [hrow]; exact flipRow_ne_of_ne hf (by decide))]
               exact colAt_ne_some_empty_a hB_emp _ _)
          · rw [colAt_update_of_row_ne _ (by rw [hrow]; exact flipRow_ne_of_ne hf (by decide))]
            exact colAt_ne_some_empty_a hB_emp _ _
          · rw [stepDir_true, colAt_update_of_col_ne _ (by omega),
              show (vB.2 : ℤ) - 1 = (j : ℤ) by omega]; exact h1j_ne
          · rw [stepDir_true, colAt_update_of_col_ne _ (by omega), hstepR, h1j2]; simp [Ne.symm hc1]
        let c₂ := Function.update (Function.update c vB (some aB)) (flipRow hf 1, vB.2) (some c1)
        have h1B_c₂ : colAt c₂ (flipRow hf 1) vB.2 = some c1 :=
          colAt_two_self_A c vB (flipRow hf 1, vB.2) aB c1
        have h2j_c₂ : colAt c₂ (flipRow hf 2) ((vB.2 : ℤ) - stepDir true) = some c1 := by
          rw [stepDir_true, colAt_two_of_col_ne c (by omega) (by omega),
            show (vB.2 : ℤ) - 1 = (j : ℤ) by omega]; exact hL2
        exact aliceRestores_sameCol_merge_clean h hB hnb hnoSpec hA hprev_ne hnext_ne
          (isSafe_of_colAt_a h1B_c₂)
          (isSafeVertex_of_flip_corner_neg (r₁ := 2) (r₂ := 1) (isRight := true)
            (by rw [pathGraph_adj]; decide) h1B_c₂ h2j_c₂)

end Case3Alpha

end Papers.arxiv_2412_17668
