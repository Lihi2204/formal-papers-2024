module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Pollyceno, Anubhav Chaturvedi,
   Chithra Raj, Pedro R. Dieguez, Marcin Pawłowski, "Security of device-independent quantum key
   distribution via monogamy relations from multipartite information causality",
   arXiv:2405.20115 (v1), https://arxiv.org/abs/2405.20115, DOI:
   https://doi.org/10.1103/jnng-m87v. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20115.BipartiteWiringIC

/-!
# Piecewise Bipartite Information Causality Monogamy Curve and Tsirelson No-Go

Establishes all-wiring CHSH upper bounds across all six tripartite bipartitions and all CHSH
relabelings (`chshValue_wiredCorrelation_slice_le`, `chshValue_wiredCorrelationBipartition_le`,
`chshRelab_wiredCorrelationBipartition_le`), proves the optimal projection wiring converse
(`wOpt`, `wiredCorrelation_wOpt_eq_marginalAB`, `not_bipartiteProtocolIC_of_gt_inv_sqrt_two_ab`,
`not_bipartiteProtocolIC_of_gt_inv_sqrt_two_be`), characterizes the full piecewise bipartite
$\mathcal{IC}$ monogamy curve $\min(\beta_Q, 3/2 - \beta(\mathcal{A}, \mathcal{B}))$ on
$[1/2, \beta_Q]$ (`bipartiteIC_slice_monogamy`), and proves the strengthened Tsirelson-point
failure of CHSH monogamy and DIQKD security (`bipartiteIC_no_monogamy_at_tsirelson`). All results
use standard Lean axioms.

## Main declarations

- `chshValue_swapBipartiteParties`, `chshRelab_swapBipartiteParties`,
  `chshValue_wiredCorrelation_slice_le`, `chshValue_relabel_wiredCorrelation_slice_le`,
  `chshValue_wiredCorrelationBipartition_le`, `chshRelab_wiredCorrelationBipartition_le`.
- `wOpt`, `wOpt_def`, `wiredCorrelation_wOpt_eq_marginalAB`,
  `exists_optimal_wiring_isotropicBox3`, `wiredCorrelationBipartition_E_BA_wOpt_eq`,
  `not_bipartiteProtocolIC_of_gt_inv_sqrt_two_ab`,
  `not_bipartiteProtocolIC_of_gt_inv_sqrt_two_be`.
- `bipartiteICMonogamyBound_eq_tsirelsonBound`, `bipartiteICMonogamyBound_eq_nsMonogamyBound`,
  `bipartiteIC_slice_monogamy`, `bipartiteIC_no_monogamy_at_tsirelson`.

## Source correspondence

From `main.tex` (`arXiv:2405.20115v1`, L213–225) and
`\label{fig:slice}`:
- `\label{eq:wiring}` and bipartite $\mathcal{IC}$ monogamy curve (`main.tex:224`):
  `chshValue_wiredCorrelationBipartition_le`, `bipartiteIC_slice_monogamy`,
  `bipartiteIC_no_monogamy_at_tsirelson`.
-/

public section

namespace Papers.arxiv_2405_20115

open scoped BigOperators

/-! ### All-wiring CHSH bounds, optimal projection converse, and no-go threshold -/

section WiredCHSHAndConverse

/-- Invariance of `chshValue` under swapping parties `A` and `B`. -/
theorem chshValue_swapBipartiteParties (q : BinaryBipartiteCorr) :
    chshValue (swapBipartiteParties q) = chshValue q := by
  rw [chshValue_def, chshValue_def, Finset.sum_comm]
  refine congrArg (· / 4) (Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_)
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [swapBipartiteParties_apply, Bool.xor_comm b a, Bool.and_comm x y]

/-- Symmetry of `chshRelab` under swapping parties `A` and `B` (exchanging `rx` and `ry`). -/
theorem chshRelab_swapBipartiteParties (rx ry flip : Bool) (q : BinaryBipartiteCorr) :
    chshRelab rx ry flip (swapBipartiteParties q) = chshRelab ry rx flip q := by
  rw [chshRelab_def, chshRelab_def, Finset.sum_comm]
  refine congrArg (· / 4) (Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_)
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [swapBipartiteParties_apply, Bool.xor_comm b a, Bool.and_comm (xor x rx) (xor y ry)]

private lemma chshValue_le_localBound_of_indep_x {q : BinaryBipartiteCorr}
    (hq : IsBipartiteCorr q) (hind : ∀ x y a b, q x y a b = q false y a b) :
    chshValue q ≤ 3 / 4 := by
  have hnn := fun a b ↦ hq.1 false false a b
  have h0 := hq.2 false false; have h1 := hq.2 false true; rw [chshValue_def]
  simp only [Fintype.sum_bool, hind true false, hind true true, Bool.and_true, Bool.and_false,
    Bool.false_xor, Bool.true_xor, Bool.not_true, Bool.not_false, ↓reduceIte, Bool.true_eq_false,
    Bool.false_eq_true] at h0 h1 ⊢; linarith [hnn false true, hnn true false]

private lemma wiredCorrelation_add_smul (w : Wiring) (c₁ c₂ : ℝ)
    (p₁ p₂ : TripartiteCorrelation) :
    wiredCorrelation w (fun x y z a b e ↦ c₁ * p₁ x y z a b e + c₂ * p₂ x y z a b e) =
      fun x' y' a' b' ↦ c₁ * wiredCorrelation w p₁ x' y' a' b' +
        c₂ * wiredCorrelation w p₂ x' y' a' b' := by
  ext x' y' a' b'; simp only [wiredCorrelation_apply, Fintype.sum_bool]; split_ifs <;> ring

private lemma chshValue_wiredCorrelation_eq_half_of_indep_a {p : TripartiteCorrelation}
    (hp : IsTripartiteCorr p) (hns : IsNoSignaling3 p)
    (hind : ∀ x y z a₁ a₂ b e, p x y z a₁ b e = p x y z a₂ b e) {w : Wiring}
    (hbij : w.f2 false ≠ w.f2 true) : chshValue (wiredCorrelation w p) = 1 / 2 := by
  let q := wiredCorrelation w p; have hval := isBipartiteCorr_wiredCorrelation hp hns w
  have heq : ∀ x' y' b' : Bool, q x' y' false b' = q x' y' true b' := fun x' y' b' ↦ by
    simp only [q, wiredCorrelation_apply, Fintype.sum_bool]
    rw [hind (w.f1 x') (w.f3 y' (w.f4 y') false) (w.f4 y') true false false false,
      hind (w.f1 x') (w.f3 y' (w.f4 y') true) (w.f4 y') true false false true,
      hind (w.f1 x') (w.f3 y' (w.f4 y') false) (w.f4 y') true false true false,
      hind (w.f1 x') (w.f3 y' (w.f4 y') true) (w.f4 y') true false true true]
    cases hft : w.f2 true <;> cases hff : w.f2 false
    · exact absurd (hff.trans hft.symm) hbij
    · simp
    · simp
    · exact absurd (hff.trans hft.symm) hbij
  have hsum_b : ∀ x' y' : Bool, q x' y' false false + q x' y' false true = 1 / 2 := fun x' y' ↦ by
    have hn := hval.2 x' y'; change ∑ a', ∑ b', q x' y' a' b' = 1 at hn
    simp only [Fintype.sum_bool, ← heq x' y'] at hn; linarith
  rw [chshValue_def]
  have h2 : (∑ x' : Bool, ∑ y' : Bool, ∑ a' : Bool, ∑ b' : Bool,
      if xor a' b' = (x' && y') then q x' y' a' b' else 0) = 2 := by
    simp only [Fintype.sum_bool, ← heq, Bool.and_false, Bool.and_true, Bool.false_xor,
      Bool.true_xor, Bool.not_true, Bool.not_false, ↓reduceIte, Bool.true_eq_false,
      Bool.false_eq_true]
    linarith [hsum_b false false, hsum_b false true, hsum_b true false, hsum_b true true]
  rw [h2]; norm_num

private lemma chshValue_wiredCorrelation_perm_le {α γ : ℝ} (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hsum : α + γ ≤ 1) (bp : TripartiteBipartition)
    (hbp : bp = .A_BE ∨ bp = .A_EB) (w : Wiring) :
    chshValue (wiredCorrelation w (permuteTripartite bp (isotropicBox3 α γ))) ≤
      max (3 / 4) ((1 + α) / 2) := by
  have hpv := isTripartiteCorr_permuteTripartite (isTripartiteCorr_isotropicBox3 hα hγ hsum) bp
  have hns := isNoSignaling3_permuteTripartite (isNoSignaling3_isotropicBox3 α γ) bp
  by_cases hconst : w.f2 false = w.f2 true
  · exact (chshValue_le_localBound_of_indep_x (isBipartiteCorr_wiredCorrelation hpv hns w)
      (fun x _ _ _ ↦ wired_indep_x_of_f2_const hns hconst x _ _ _)).trans (le_max_left _ _)
  let p₁ := permuteTripartite bp (isotropicBox3 1 0)
  have hdecomp : permuteTripartite bp (isotropicBox3 α γ) = fun x y z a b e ↦ α * p₁ x y z a b e +
      1 * (fun x y z a b e ↦ γ * permuteTripartite bp (isotropicBox3 0 1) x y z a b e +
        (1 - α - γ) * permuteTripartite bp (isotropicBox3 0 0) x y z a b e) x y z a b e := by
    ext x y z a b e; rcases hbp with rfl | rfl <;>
      (simp only [permuteTripartite_def, isotropicBox3_apply, p₁]; ring)
  rw [hdecomp, wiredCorrelation_add_smul, wiredCorrelation_add_smul, chshValue_add_smul, one_mul,
    chshValue_add_smul]
  have hch1 : chshValue (wiredCorrelation w p₁) ≤ 1 := (chshValue_bounds
    (isBipartiteCorr_wiredCorrelation (isTripartiteCorr_permuteTripartite
      (isTripartiteCorr_isotropicBox3 zero_le_one le_rfl (by norm_num)) bp)
      (isNoSignaling3_permuteTripartite (isNoSignaling3_isotropicBox3 1 0) bp) w)).2
  have hind : ∀ {g0 : ℝ}, 0 ≤ g0 → g0 ≤ 1 →
      chshValue (wiredCorrelation w (permuteTripartite bp (isotropicBox3 0 g0))) = 1 / 2 :=
    fun {g0} hg0 hg1 ↦ chshValue_wiredCorrelation_eq_half_of_indep_a
      (isTripartiteCorr_permuteTripartite (isTripartiteCorr_isotropicBox3 le_rfl hg0 (by linarith))
        bp) (isNoSignaling3_permuteTripartite (isNoSignaling3_isotropicBox3 0 g0) bp)
      (fun x y z a₁ a₂ b e ↦ by
        rcases hbp with rfl | rfl <;> simp [permuteTripartite_def, isotropicBox3_apply]) hconst
  rw [hind zero_le_one le_rfl, hind le_rfl zero_le_one]
  exact (show α * chshValue (wiredCorrelation w p₁) +
    (γ * (1 / 2) + (1 - α - γ) * (1 / 2)) ≤ (1 + α) / 2 by nlinarith).trans (le_max_right _ _)

/-- **All-wiring CHSH bound on the tripartite isotropic slice**: for any parameters
$\alpha, \gamma \ge 0$ with $\alpha + \gamma \le 1$ and every deterministic wiring `w : Wiring`,
the wired effective correlation satisfies $\tilde{\beta} \le \max(3/4, (1 + \alpha)/2)$. -/
theorem chshValue_wiredCorrelation_slice_le {α γ : ℝ} (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hsum : α + γ ≤ 1) (w : Wiring) :
    chshValue (wiredCorrelation w (isotropicBox3 α γ)) ≤ max (3 / 4) ((1 + α) / 2) :=
  chshValue_wiredCorrelation_perm_le hα hγ hsum .A_BE (Or.inl rfl) w

/-- Relabeled all-wiring CHSH bound: `chshValue_wiredCorrelation_slice_le` remains valid under all
input/output bit-flip relabelings `(sx, sy, sa, sb)` (covering all $8$ CHSH symmetries). -/
theorem chshValue_relabel_wiredCorrelation_slice_le {α γ : ℝ} (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hsum : α + γ ≤ 1) (w : Wiring) (sx sy sa sb : Bool) :
    chshValue (fun x' y' a' b' ↦
      wiredCorrelation w (isotropicBox3 α γ) (xor x' sx) (xor y' sy) (xor a' sa) (xor b' sb)) ≤
      max (3 / 4) ((1 + α) / 2) := by
  let w' : Wiring :=
    { f1 := fun x' ↦ w.f1 (xor x' sx), f2 := fun a ↦ xor (w.f2 a) sa,
      f3 := fun y' z e ↦ w.f3 (xor y' sy) z e, f4 := fun y' ↦ w.f4 (xor y' sy),
      f5 := fun b e ↦ xor (w.f5 b e) sb }
  have heq : (fun x' y' a' b' ↦
      wiredCorrelation w (isotropicBox3 α γ) (xor x' sx) (xor y' sy) (xor a' sa) (xor b' sb)) =
      wiredCorrelation w' (isotropicBox3 α γ) := by
    ext x' y' a' b'; simp only [wiredCorrelation_apply, w']
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun e _ ↦ if_congr ?_ rfl rfl
    cases w.f2 a <;> cases w.f5 b e <;> cases a' <;> cases b' <;> cases sa <;> cases sb <;> decide
  rw [heq]; exact chshValue_wiredCorrelation_slice_le hα hγ hsum w'

private def baeSliceHalf (y_eff f1_0 z g0 g1 b00 b01 b10 b11 : Bool) : Nat :=
  let xsum (xp : Bool) : Nat :=
    let u1 := xor f1_0 xp
    let row (o1 o2 o3 : Bool) : Nat :=
      let u2 := if o3 then g1 else g0
      let w := (if xor o2 o1 == (u2 && u1) then 1 else 0) +
        (if xor o3 o1 == (z && u1) then 1 else 0)
      let bp := if o2 then (if o3 then b11 else b10) else (if o3 then b01 else b00)
      if xor o1 bp == (xp && y_eff) then w else 0
    [false, true].foldl (fun acc o1 ↦ acc + [false, true].foldl (fun a2 o2 ↦ a2 +
      [false, true].foldl (fun a3 o3 ↦ a3 + row o1 o2 o3) 0) 0) 0
  xsum false + xsum true
private lemma baeHalf_ok :
    (let bs := [false, true]
     bs.all fun y_eff ↦ bs.all fun f1_0 ↦ bs.all fun z ↦ bs.all fun g0 ↦ bs.all fun g1 ↦
     bs.all fun b00 ↦ bs.all fun b01 ↦ bs.all fun b10 ↦ bs.all fun b11 ↦
       Nat.ble (baeSliceHalf y_eff f1_0 z g0 g1 b00 b01 b10 b11) 12) = true := by decide
private lemma baeSliceHalf_le (y_eff f1_0 z g0 g1 b00 b01 b10 b11 : Bool) :
    baeSliceHalf y_eff f1_0 z g0 g1 b00 b01 b10 b11 ≤ 12 := by
  have hb : ∀ x : Bool, x ∈ ([false, true] : List Bool) := fun x ↦ by cases x <;> decide
  exact Nat.ble_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp baeHalf_ok _ (hb y_eff)) _ (hb f1_0))
    _ (hb z)) _ (hb g0)) _ (hb g1)) _ (hb b00)) _ (hb b01)) _ (hb b10)) _ (hb b11))
private lemma bool_fun_of_ne (f : Bool → Bool) (h : f false ≠ f true) (x : Bool) :
    f x = xor (f false) x := by
  cases h0 : f false <;> cases h1 : f true <;>
    [exact absurd (h0.trans h1.symm) h; cases x <;> simp [h0, h1];
     cases x <;> simp [h0, h1]; exact absurd (h0.trans h1.symm) h]
private lemma sum_wired_xor (w : Wiring) (F : Bool → Bool → Bool → ℝ) (t : Bool) :
    (∑ a' : Bool, ∑ b' : Bool, if xor a' b' = t then
      ∑ a0 : Bool, ∑ b0 : Bool, ∑ e0 : Bool,
        if w.f2 a0 = a' ∧ w.f5 b0 e0 = b' then F a0 b0 e0 else 0 else 0) =
    ∑ a0 : Bool, ∑ b0 : Bool, ∑ e0 : Bool,
      if xor (w.f2 a0) (w.f5 b0 e0) = t then F a0 b0 e0 else 0 := by
  simp only [Fintype.sum_bool]; cases w.f2 true <;> cases w.f2 false <;>
    cases w.f5 true true <;> cases w.f5 true false <;> cases w.f5 false true <;>
    cases w.f5 false false <;> cases t <;> simp <;> ring
private lemma chshValue_wired_B_AE_half (w : Wiring) :
    chshValue (wiredCorrelationBipartition .B_AE w (isotropicBox3 (1 / 2) (1 / 2))) ≤ 3 / 4 := by
  have hpv := isTripartiteCorr_permuteTripartite (isTripartiteCorr_isotropicBox3
    (α := 1 / 2) (γ := 1 / 2) (by norm_num) (by norm_num) (by norm_num)) .B_AE
  have hns := isNoSignaling3_permuteTripartite (isNoSignaling3_isotropicBox3 (1 / 2) (1 / 2)) .B_AE
  by_cases hf2c : w.f2 false = w.f2 true
  · exact chshValue_le_localBound_of_indep_x (isBipartiteCorr_wiredCorrelation hpv hns w)
      (fun x _ _ _ ↦ wired_indep_x_of_f2_const hns hf2c x _ _ _)
  by_cases hf1c : w.f1 false = w.f1 true
  · exact chshValue_le_localBound_of_indep_x (isBipartiteCorr_wiredCorrelation hpv hns w)
      fun x _ _ _ ↦ by
        simp only [wiredCorrelationBipartition_def, wiredCorrelation_apply]; cases x <;> simp [hf1c]
  have hf2 : ∀ a, w.f2 a = xor a (w.f2 false) := fun a ↦ by
    rw [Bool.xor_comm, ← bool_fun_of_ne w.f2 hf2c a]
  have hf1 : ∀ x, w.f1 x = xor (w.f1 false) x := bool_fun_of_ne w.f1 hf1c
  have hy : ∀ y' : Bool,
      (∑ xp : Bool, ∑ a' : Bool, ∑ b' : Bool, if xor a' b' = (xp && y') then
        wiredCorrelationBipartition .B_AE w (isotropicBox3 (1 / 2) (1 / 2)) xp y' a' b' else 0) =
      (baeSliceHalf y' (w.f1 false) (w.f4 y') (w.f3 y' (w.f4 y') false)
        (w.f3 y' (w.f4 y') true) (xor (w.f2 false) (w.f5 false false))
        (xor (w.f2 false) (w.f5 false true)) (xor (w.f2 false) (w.f5 true false))
        (xor (w.f2 false) (w.f5 true true)) : ℝ) / 8 := fun y' ↦ by
    have hrow : ∀ o1 o2 o3 xp : Bool,
        let z := w.f4 y'; let u1 := xor (w.f1 false) xp
        let u2 := if o3 then w.f3 y' z true else w.f3 y' z false
        let wt := (if xor o2 o1 == (u2 && u1) then 1 else 0) +
          (if xor o3 o1 == (z && u1) then 1 else 0)
        let bp := if o2 then (if o3 then xor (w.f2 false) (w.f5 true true)
            else xor (w.f2 false) (w.f5 true false))
          else (if o3 then xor (w.f2 false) (w.f5 false true)
            else xor (w.f2 false) (w.f5 false false))
        (if xor (w.f2 o1) (w.f5 o2 o3) = (xp && y') then permuteTripartite .B_AE
          (isotropicBox3 (1 / 2) (1 / 2)) (w.f1 xp) (w.f3 y' z o3) z o1 o2 o3 else 0) =
        ((if xor o1 bp == (xp && y') then wt else 0 : Nat) : ℝ) / 8 := by
      intro o1 o2 o3 xp; rw [permuteTripartite_def]; dsimp only
      rw [isotropicBox3_apply, hf2 o1, hf1 xp]
      have hbp : xor (xor o1 (w.f2 false)) (w.f5 o2 o3) = xor o1 (if o2 then
          (if o3 then xor (w.f2 false) (w.f5 true true) else xor (w.f2 false) (w.f5 true false))
        else (if o3 then xor (w.f2 false) (w.f5 false true)
          else xor (w.f2 false) (w.f5 false false))) := by
        cases o1 <;> cases o2 <;> cases o3 <;> cases w.f2 false <;> cases w.f5 false false <;>
          cases w.f5 false true <;> cases w.f5 true false <;> cases w.f5 true true <;> rfl
      have hgu : (if o3 then w.f3 y' (w.f4 y') true else w.f3 y' (w.f4 y') false) =
          w.f3 y' (w.f4 y') o3 := by cases o3 <;> rfl
      rw [hbp, hgu]; simp only [beq_iff_eq]; split_ifs <;> norm_num
    simp_rw [wiredCorrelationBipartition_def, wiredCorrelation_apply, sum_wired_xor]
    dsimp only [baeSliceHalf]
    simp only [Fintype.sum_bool, List.foldl_cons, List.foldl_nil, Nat.zero_add, hrow]
    push_cast; ring
  have hb : ∀ y', (baeSliceHalf y' (w.f1 false) (w.f4 y') (w.f3 y' (w.f4 y') false)
      (w.f3 y' (w.f4 y') true) (xor (w.f2 false) (w.f5 false false))
      (xor (w.f2 false) (w.f5 false true)) (xor (w.f2 false) (w.f5 true false))
      (xor (w.f2 false) (w.f5 true true)) : ℝ) ≤ 12 := fun _ ↦ by exact_mod_cast baeSliceHalf_le ..
  rw [chshValue_def, Finset.sum_comm, Fintype.sum_bool, hy false, hy true]
  linarith [hb false, hb true]
private lemma chshValue_wired_B_AE_le {α γ : ℝ} (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hsum : α + γ ≤ 1)
    (w : Wiring) :
    chshValue (wiredCorrelationBipartition .B_AE w (isotropicBox3 α γ)) ≤
      max (3 / 4) ((1 + max α γ) / 2) := by
  have hpv := isTripartiteCorr_permuteTripartite (isTripartiteCorr_isotropicBox3 hα hγ hsum) .B_AE
  have hns := isNoSignaling3_permuteTripartite (isNoSignaling3_isotropicBox3 α γ) .B_AE
  by_cases hconst : w.f2 false = w.f2 true
  · exact (chshValue_le_localBound_of_indep_x (isBipartiteCorr_wiredCorrelation hpv hns w)
      (fun x _ _ _ ↦ wired_indep_x_of_f2_const hns hconst x _ _ _)).trans (le_max_left _ _)
  have hmix : ∀ (t0 t1 t2 a0 g0 : ℝ), 0 ≤ a0 → 0 ≤ g0 → a0 + g0 ≤ 1 → 0 ≤ t1 → 0 ≤ t2 →
      (isotropicBox3 α γ = fun x y z a b e ↦ t0 * isotropicBox3 0 0 x y z a b e +
        1 * (fun x y z a b e ↦ t1 * isotropicBox3 a0 g0 x y z a b e +
          t2 * isotropicBox3 (1 / 2) (1 / 2) x y z a b e) x y z a b e) →
      chshValue (wiredCorrelationBipartition .B_AE w (isotropicBox3 α γ)) ≤
        t0 * (1 / 2) + t1 * 1 + t2 * (3 / 4) := fun t0 t1 t2 a0 g0 ha0 hg0 hsg ht1 ht2 heq ↦ by
    have hperm : permuteTripartite .B_AE (isotropicBox3 α γ) = fun x y z a b e ↦
        t0 * permuteTripartite .B_AE (isotropicBox3 0 0) x y z a b e + 1 * (fun x y z a b e ↦
          t1 * permuteTripartite .B_AE (isotropicBox3 a0 g0) x y z a b e +
          t2 * permuteTripartite .B_AE (isotropicBox3 (1 / 2) (1 / 2)) x y z a b e)
          x y z a b e := by
      ext x y z a b e
      exact congr_fun (congr_fun (congr_fun (congr_fun (congr_fun (congr_fun heq y) x) z) b) a) e
    rw [wiredCorrelationBipartition_def, hperm, wiredCorrelation_add_smul,
      wiredCorrelation_add_smul, chshValue_add_smul, one_mul, chshValue_add_smul]
    have h0 := chshValue_wiredCorrelation_eq_half_of_indep_a
      (isTripartiteCorr_permuteTripartite (isTripartiteCorr_isotropicBox3 le_rfl le_rfl
        (by norm_num)) .B_AE)
      (isNoSignaling3_permuteTripartite (isNoSignaling3_isotropicBox3 0 0) .B_AE)
      (fun x y z _ _ b e ↦ by simp [permuteTripartite_def, isotropicBox3_apply]) hconst
    have h1 := (chshValue_bounds (isBipartiteCorr_wiredCorrelationBipartition
      (isTripartiteCorr_isotropicBox3 ha0 hg0 hsg) (isNoSignaling3_isotropicBox3 a0 g0)
      .B_AE w)).2
    have h2 := chshValue_wired_B_AE_half w
    rw [wiredCorrelationBipartition_def] at h1 h2
    rw [h0]; nlinarith [mul_le_mul_of_nonneg_left h1 ht1, mul_le_mul_of_nonneg_left h2 ht2]
  rcases le_total γ α with hga | hag
  · refine (hmix (1 - α - γ) (α - γ) (2 * γ) 1 0 zero_le_one le_rfl (by norm_num)
      (sub_nonneg.mpr hga) (by linarith) (by
        ext x y z a b e; by_cases h1 : xor a b = (x && y) <;>
          by_cases h2 : xor e b = (z && y) <;>
          simp only [isotropicBox3_apply, h1, h2, ↓reduceIte] <;> ring)).trans ?_
    rw [max_eq_left hga]; exact (show (1 - α - γ) * (1 / 2) + (α - γ) * 1 + 2 * γ * (3 / 4) ≤
      (1 + α) / 2 by linarith).trans (le_max_right _ _)
  · refine (hmix (1 - α - γ) (γ - α) (2 * α) 0 1 le_rfl zero_le_one (by norm_num)
      (sub_nonneg.mpr hag) (by linarith) (by
        ext x y z a b e; by_cases h1 : xor a b = (x && y) <;>
          by_cases h2 : xor e b = (z && y) <;>
          simp only [isotropicBox3_apply, h1, h2, ↓reduceIte] <;> ring)).trans ?_
    rw [max_eq_right hag]; exact (show (1 - α - γ) * (1 / 2) + (γ - α) * 1 + 2 * α * (3 / 4) ≤
      (1 + γ) / 2 by linarith).trans (le_max_right _ _)

/-- **All-wiring CHSH bound across all six tripartite bipartitions**: for $\alpha, \gamma \ge 0$
with $\alpha + \gamma \le 1$, every `bp : TripartiteBipartition`, and every `w : Wiring`,
`chshValue (wiredCorrelationBipartition bp w (isotropicBox3 α γ)) ≤ max (3/4) ((1 + max α γ)/2)`.
-/
theorem chshValue_wiredCorrelationBipartition_le {α γ : ℝ} (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hsum : α + γ ≤ 1) (bp : TripartiteBipartition) (w : Wiring) :
    chshValue (wiredCorrelationBipartition bp w (isotropicBox3 α γ)) ≤
      max (3 / 4) ((1 + max α γ) / 2) := by
  have hmax : ∀ x m : ℝ, x ≤ m → max (3 / 4) ((1 + x) / 2) ≤ max (3 / 4) ((1 + m) / 2) :=
    fun _ _ h ↦ max_le_max le_rfl (by linarith)
  cases bp
  · exact (chshValue_wiredCorrelation_perm_le hα hγ hsum .A_BE (Or.inl rfl) w).trans
      (hmax α (max α γ) (le_max_left _ _))
  · exact (chshValue_wiredCorrelation_perm_le hα hγ hsum .A_EB (Or.inr rfl) w).trans
      (hmax α (max α γ) (le_max_left _ _))
  · rw [wiredCorrelationBipartition_def,
      show permuteTripartite .E_BA (isotropicBox3 α γ) =
        permuteTripartite .A_BE (isotropicBox3 γ α) from (swapAE_isotropicBox3 .A_BE α γ).symm]
    exact (chshValue_wiredCorrelation_perm_le hγ hα (by linarith) .A_BE (Or.inl rfl) w).trans
      (hmax γ (max α γ) (le_max_right _ _))
  · rw [wiredCorrelationBipartition_def,
      show permuteTripartite .E_AB (isotropicBox3 α γ) =
        permuteTripartite .A_EB (isotropicBox3 γ α) from (swapAE_isotropicBox3 .A_EB α γ).symm]
    exact (chshValue_wiredCorrelation_perm_le hγ hα (by linarith) .A_EB (Or.inr rfl) w).trans
      (hmax γ (max α γ) (le_max_right _ _))
  · exact chshValue_wired_B_AE_le hα hγ hsum w
  · rw [show wiredCorrelationBipartition .B_EA w (isotropicBox3 α γ) =
        wiredCorrelationBipartition .B_AE w (isotropicBox3 γ α) from by
      simp only [wiredCorrelationBipartition_def]; rw [swapAE_isotropicBox3 .B_AE α γ]; rfl]
    simpa only [max_comm γ α] using chshValue_wired_B_AE_le hγ hα (by linarith) w

/-- **Relabeled all-wiring CHSH bound across all six bipartitions**: `chshRelab` of any wired
correlation across any bipartition on the slice satisfies the bound
`max (3/4) ((1 + max α γ)/2)`. -/
theorem chshRelab_wiredCorrelationBipartition_le {α γ : ℝ} (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hsum : α + γ ≤ 1) (bp : TripartiteBipartition) (w : Wiring) (rx ry flip : Bool) :
    chshRelab rx ry flip (wiredCorrelationBipartition bp w (isotropicBox3 α γ)) ≤
      max (3 / 4) ((1 + max α γ) / 2) := by
  let w' : Wiring :=
    { f1 := fun x' ↦ w.f1 (xor x' rx), f2 := fun a ↦ xor (w.f2 a) flip,
      f3 := fun y' z e ↦ w.f3 (xor y' ry) z e, f4 := fun y' ↦ w.f4 (xor y' ry), f5 := w.f5 }
  have heq : chshRelab rx ry flip (wiredCorrelationBipartition bp w (isotropicBox3 α γ)) =
      chshValue (wiredCorrelationBipartition bp w' (isotropicBox3 α γ)) := by
    rw [chshRelab_def, chshValue_def]; congr 1
    have hx : ∀ (q : Bool → Bool → ℝ) (x' y' : Bool),
        (∑ a' : Bool, ∑ b' : Bool, if xor a' b' = xor (x' && y') flip then q a' b' else 0) =
        ∑ a' : Bool, ∑ b' : Bool,
          if xor a' b' = (x' && y') then q (xor a' flip) b' else 0 := fun q x' y' ↦ by
      simp only [Fintype.sum_bool]; cases flip <;> cases x' && y' <;> simp <;> ring
    have hre : ∀ f : Bool → Bool → ℝ, (∑ x : Bool, ∑ y : Bool, f x y) =
        ∑ x' : Bool, ∑ y' : Bool, f (xor x' rx) (xor y' ry) := fun f ↦ by
      simp only [Fintype.sum_bool]; cases rx <;> cases ry <;> simp <;> ring
    rw [hre]; refine Finset.sum_congr rfl fun x' _ ↦ Finset.sum_congr rfl fun y' _ ↦ ?_
    rw [hx]; refine Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun b' _ ↦ ?_
    have hpt : wiredCorrelationBipartition bp w (isotropicBox3 α γ)
        (xor x' rx) (xor y' ry) (xor a' flip) b' =
        wiredCorrelationBipartition bp w' (isotropicBox3 α γ) x' y' a' b' := by
      simp only [wiredCorrelationBipartition_def, wiredCorrelation_apply, w']
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
        Finset.sum_congr rfl fun e _ ↦ if_congr ?_ rfl rfl
      cases w.f2 a <;> cases a' <;> cases flip <;> cases w.f5 b e <;> cases b' <;> simp
    have hinv : xor (xor x' rx) rx = x' ∧ xor (xor y' ry) ry = y' := by
      cases x' <;> cases rx <;> cases y' <;> cases ry <;> simp
    rw [hpt, hinv.1, hinv.2]
  rw [heq]; exact chshValue_wiredCorrelationBipartition_le hα hγ hsum bp w'

/-- Canonical projection wiring isolating Alice and Bob's marginal correlation. -/
@[expose] def wOpt : Wiring :=
  { f1 := id, f2 := id, f3 := fun y' _ _ ↦ y', f4 := fun _ ↦ false, f5 := fun b _ ↦ b }

/-- Definitional unfolding of `wOpt`. -/
lemma wOpt_def :
    wOpt = { f1 := id, f2 := id, f3 := fun y' _ _ ↦ y', f4 := fun _ ↦ false, f5 := fun b _ ↦ b } :=
  rfl

/-- Applying the projection wiring `wOpt` to any tripartite correlation yields `marginalAB p`. -/
theorem wiredCorrelation_wOpt_eq_marginalAB (p : TripartiteCorrelation) :
    wiredCorrelation wOpt p = marginalAB p := by
  ext x' y' a' b'; rw [wiredCorrelation_apply, marginalAB_apply]
  simp only [wOpt_def, id_eq, Fintype.sum_bool]; cases a' <;> cases b' <;> simp

/-- The projection wiring `wOpt` maps `isotropicBox3 α γ` to `isotropicBox2 α`. -/
theorem exists_optimal_wiring_isotropicBox3 (α γ : ℝ) :
    wiredCorrelation wOpt (isotropicBox3 α γ) = isotropicBox2 α := by
  rw [wiredCorrelation_wOpt_eq_marginalAB, ← slice3D_zero, marginalAB_slice3D]

/-- Under bipartition `.E_BA`, the projection wiring `wOpt` maps `isotropicBox3 α γ` to
`isotropicBox2 γ`. -/
theorem wiredCorrelationBipartition_E_BA_wOpt_eq (α γ : ℝ) :
    wiredCorrelationBipartition .E_BA wOpt (isotropicBox3 α γ) = isotropicBox2 γ := by
  rw [wiredCorrelationBipartition_def,
    show permuteTripartite .E_BA (isotropicBox3 α γ) =
      permuteTripartite .A_BE (isotropicBox3 γ α) from (swapAE_isotropicBox3 .A_BE α γ).symm,
    permuteTripartite_def]
  exact exists_optimal_wiring_isotropicBox3 γ α

private lemma bipartiteProtocolIC_congr {q₁ q₂ : BinaryBipartiteCorr} (h : q₁ = q₂)
    (hq₁ : IsBipartiteCorr q₁) (hq₂ : IsBipartiteCorr q₂) :
    BipartiteProtocolIC q₁ hq₁ ↔ BipartiteProtocolIC q₂ hq₂ := by subst h; rfl

/-- Beyond Tsirelson's threshold $\alpha > 1/\sqrt{2}$ on `isotropicBox3 α γ`, `wOpt` across `.A_BE`
violates `BipartiteProtocolIC`. -/
theorem not_bipartiteProtocolIC_of_gt_inv_sqrt_two_ab {α γ : ℝ} (hα : 1 / Real.sqrt 2 < α)
    (hγ : 0 ≤ γ) (hsum : α + γ ≤ 1)
    (hq : IsBipartiteCorr (wiredCorrelationBipartition .A_BE wOpt (isotropicBox3 α γ)) :=
      isBipartiteCorr_wiredCorrelationBipartition
        (isTripartiteCorr_isotropicBox3
          ((by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 2).trans hα.le) hγ hsum)
        (isNoSignaling3_isotropicBox3 α γ) .A_BE wOpt) :
    ¬ BipartiteProtocolIC (wiredCorrelationBipartition .A_BE wOpt (isotropicBox3 α γ)) hq := by
  have hα0 : 0 ≤ α := (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 2).trans hα.le
  rw [bipartiteProtocolIC_congr (by rw [wiredCorrelationBipartition_def, permuteTripartite_def,
      exists_optimal_wiring_isotropicBox3]) hq (isBipartiteCorr_isotropicBox2 hα0 (by linarith)),
    bipartiteProtocolIC_isotropicBox2_iff hα0 (by linarith)]; linarith

/-- Beyond Tsirelson's threshold $\gamma > 1/\sqrt{2}$ on `isotropicBox3 α γ`, `wOpt` across `.E_BA`
violates `BipartiteProtocolIC`. -/
theorem not_bipartiteProtocolIC_of_gt_inv_sqrt_two_be {α γ : ℝ} (hα : 0 ≤ α)
    (hγ : 1 / Real.sqrt 2 < γ) (hsum : α + γ ≤ 1)
    (hq : IsBipartiteCorr (wiredCorrelationBipartition .E_BA wOpt (isotropicBox3 α γ)) :=
      isBipartiteCorr_wiredCorrelationBipartition
        (isTripartiteCorr_isotropicBox3 hα
          ((by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 2).trans hγ.le) hsum)
        (isNoSignaling3_isotropicBox3 α γ) .E_BA wOpt) :
    ¬ BipartiteProtocolIC (wiredCorrelationBipartition .E_BA wOpt (isotropicBox3 α γ)) hq := by
  have hγ0 : 0 ≤ γ := (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 2).trans hγ.le
  rw [bipartiteProtocolIC_congr (wiredCorrelationBipartition_E_BA_wOpt_eq α γ) hq
    (isBipartiteCorr_isotropicBox2 hγ0 (by linarith)),
    bipartiteProtocolIC_isotropicBox2_iff hγ0 (by linarith)]; linarith

end WiredCHSHAndConverse

/-! ### Piecewise bipartite IC monogamy curve and failure of monogamy at Tsirelson's bound -/

section BipartiteMonogamyCurve

/-- Flat plateau branch of the bipartite $\mathcal{IC}$ monogamy curve:
$f_{\mathrm{bip\text{-}\mathcal{IC}}}^M(b) = \beta_Q$ for $b \le 1 - \frac{1}{2\sqrt{2}}$. -/
theorem bipartiteICMonogamyBound_eq_tsirelsonBound {b : ℝ}
    (hb : b ≤ 1 - 1 / (2 * Real.sqrt 2)) :
    bipartiteICMonogamyBound b = tsirelsonBound := by
  rw [bipartiteICMonogamyBound_def, nsMonogamyBound_def, tsirelsonBound_def]
  exact min_eq_left (by linarith [show 1 / (2 * Real.sqrt 2) = (1 / Real.sqrt 2) / 2 by ring])

/-- Linear no-signaling branch of the bipartite $\mathcal{IC}$ monogamy curve:
$f_{\mathrm{bip\text{-}\mathcal{IC}}}^M(b) = \frac{3}{2} - b$ for
$b \ge 1 - \frac{1}{2\sqrt{2}}$. -/
theorem bipartiteICMonogamyBound_eq_nsMonogamyBound {b : ℝ}
    (hb : 1 - 1 / (2 * Real.sqrt 2) ≤ b) :
    bipartiteICMonogamyBound b = nsMonogamyBound b := by
  rw [bipartiteICMonogamyBound_def, nsMonogamyBound_def, tsirelsonBound_def]
  exact min_eq_right (by linarith [show 1 / (2 * Real.sqrt 2) = (1 / Real.sqrt 2) / 2 by ring])

/-- **Complete bipartite $\mathcal{IC}$ monogamy characterization on the isotropic slice**
(`main.tex:224`, solid blue curve in `\label{fig:slice}`): for every $b \in [1/2, \beta_Q]$:
1. A slice point `isotropicBox3 α γ` with `chshAB = b` satisfies `BipartiteProtocolIC` across all
   deterministic wirings, all six bipartitions, and both party orientations if and only if
   $\beta(\mathcal{B}, \mathcal{E}) \le f_{\mathrm{bip\text{-}\mathcal{IC}}}^M(b)$.
2. The bound $f_{\mathrm{bip\text{-}\mathcal{IC}}}^M(b)$ is achieved on the slice with
   all-wiring, all-bipartition `BipartiteProtocolIC` holding in both orientations. -/
theorem bipartiteIC_slice_monogamy {b : ℝ} (hb0 : 1 / 2 ≤ b) (hb1 : b ≤ tsirelsonBound) :
    (∀ {α γ : ℝ}, 0 ≤ α → 0 ≤ γ → α + γ ≤ 1 →
      chshAB (isotropicBox3 α γ) = b →
      ((∀ bp w (hq : IsBipartiteCorr (wiredCorrelationBipartition bp w (isotropicBox3 α γ))),
          BipartiteProtocolIC (wiredCorrelationBipartition bp w (isotropicBox3 α γ)) hq) ∧
        (∀ bp w (hq : IsBipartiteCorr
            (swapBipartiteParties (wiredCorrelationBipartition bp w (isotropicBox3 α γ)))),
          BipartiteProtocolIC
            (swapBipartiteParties (wiredCorrelationBipartition bp w (isotropicBox3 α γ))) hq) ↔
        chshBE (isotropicBox3 α γ) ≤ bipartiteICMonogamyBound b)) ∧
    ∃ α γ : ℝ, 0 ≤ α ∧ 0 ≤ γ ∧ α + γ ≤ 1 ∧
      chshAB (isotropicBox3 α γ) = b ∧
      chshBE (isotropicBox3 α γ) = bipartiteICMonogamyBound b ∧
      (∀ bp w (hq : IsBipartiteCorr (wiredCorrelationBipartition bp w (isotropicBox3 α γ))),
        BipartiteProtocolIC (wiredCorrelationBipartition bp w (isotropicBox3 α γ)) hq) ∧
      ∀ bp w (hq : IsBipartiteCorr
          (swapBipartiteParties (wiredCorrelationBipartition bp w (isotropicBox3 α γ)))),
        BipartiteProtocolIC
          (swapBipartiteParties (wiredCorrelationBipartition bp w (isotropicBox3 α γ))) hq := by
  refine ⟨fun {α γ} hα hγ hsum hAB ↦ ⟨fun ⟨hIC, _⟩ ↦ ?_, fun hBE ↦ ?_⟩, ?_⟩
  · have hγ_le : γ ≤ 1 / Real.sqrt 2 := by_contra fun hgt ↦
      have hqE := isBipartiteCorr_wiredCorrelationBipartition
        (isTripartiteCorr_isotropicBox3 hα hγ hsum) (isNoSignaling3_isotropicBox3 α γ) .E_BA wOpt
      not_bipartiteProtocolIC_of_gt_inv_sqrt_two_be hα (not_le.mp hgt) hsum (hq := hqE)
        (hIC .E_BA wOpt hqE)
    rw [chshAB_isotropicBox3] at hAB
    rw [chshBE_isotropicBox3, bipartiteICMonogamyBound_def, tsirelsonBound_def, nsMonogamyBound_def]
    exact le_min (by linarith) (by linarith)
  · have hα_le : α ≤ 1 / Real.sqrt 2 := by
      rw [chshAB_isotropicBox3] at hAB; rw [tsirelsonBound_def] at hb1; linarith
    have hγ_le : γ ≤ 1 / Real.sqrt 2 := by
      rw [chshBE_isotropicBox3, bipartiteICMonogamyBound_def, tsirelsonBound_def] at hBE
      linarith [(min_le_left _ _).trans' hBE]
    exact ⟨fun bp w hq ↦ bipartiteProtocolIC_wiredCorrelationBipartition_pentagon
        hα hγ hα_le hγ_le hsum bp w hq,
      fun bp w hq ↦ bipartiteProtocolIC_swap_wiredCorrelationBipartition_pentagon
        hα hγ hα_le hγ_le hsum bp w hq⟩
  · let α := 2 * b - 1; let γ := min (1 / Real.sqrt 2) (1 - α)
    have hα_le : α ≤ 1 / Real.sqrt 2 := by rw [tsirelsonBound_def] at hb1; linarith
    have h1s : 1 / Real.sqrt 2 ≤ 1 := by
      have h := tsirelsonBound_bounds.2; rw [tsirelsonBound_def] at h; linarith
    have hγ0 : 0 ≤ γ := le_min (by positivity) (by linarith)
    have hsum : α + γ ≤ 1 := by linarith [min_le_right (1 / Real.sqrt 2) (1 - α)]
    have hBE : chshBE (isotropicBox3 α γ) = bipartiteICMonogamyBound b := by
      rw [chshBE_isotropicBox3, bipartiteICMonogamyBound_def, tsirelsonBound_def,
        nsMonogamyBound_def]; dsimp only [α, γ]
      rcases le_total (1 / Real.sqrt 2) (1 - (2 * b - 1)) with hle | hge
      · rw [min_eq_left hle, min_eq_left (by linarith)]
      · rw [min_eq_right hge, min_eq_right (by linarith)]; ring
    exact ⟨α, γ, by linarith, hγ0, hsum, by rw [chshAB_isotropicBox3]; dsimp [α]; ring, hBE,
      fun bp w hq ↦ bipartiteProtocolIC_wiredCorrelationBipartition_pentagon
        (by linarith) hγ0 hα_le (min_le_left _ _) hsum bp w hq,
      fun bp w hq ↦ bipartiteProtocolIC_swap_wiredCorrelationBipartition_pentagon
        (by linarith) hγ0 hα_le (min_le_left _ _) hsum bp w hq⟩

private lemma bitEntropy_six_sevenths_gt_half : (1 / 2 : ℝ) < bitEntropy (6 / 7) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_pow : 7 * Real.log 2 + 12 * Real.log 6 < 14 * Real.log 7 := by
    have hlt := Real.log_lt_log (by positivity) (show (2 : ℝ) ^ 7 * 6 ^ 12 < 7 ^ 14 by norm_num)
    rwa [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_pow] at hlt
  have hbin : Real.binEntropy (6 / 7) = (7 * Real.log 7 - 6 * Real.log 6) / 7 := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]; dsimp only
    rw [show (1 : ℝ) - 6 / 7 = 1 / 7 by norm_num, Real.log_div (by norm_num) (by norm_num),
      one_div, Real.log_inv]; ring
  rw [bitEntropy_def, Real.qaryEntropyBase_def, Nat.cast_ofNat, Real.qaryEntropy_two, hbin,
    lt_div_iff₀ hlog2]; linarith

/-- **Failure of CHSH monogamy and DIQKD security from bipartite $\mathcal{IC}$ at Tsirelson's
bound**: on the isotropic slice at $\alpha = 1 / \sqrt{2}$, $\gamma = 1 - 1 / \sqrt{2}$, the
correlation is valid and tripartite no-signaling, attains $\beta(\mathcal{A}, \mathcal{B}) =
\beta_Q$ and $\beta(\mathcal{B}, \mathcal{E}) = f_{NS}^M(\beta_Q)$, satisfies
$\tilde{\beta} \le \beta_Q$ AND full `BipartiteProtocolIC` (both Eq. (6) and repaired Eq. (7)
across every $\varepsilon \in [0, 1]$) across every deterministic wiring, all six bipartitions, and
both RAC orientations, yet exceeds the quantum monogamy bound $f_Q^M(\beta_Q) = 1/2$ and violates
the DIQKD security condition $h_2(\beta_Q) < 3 - 4 f_{NS}^M(\beta_Q)$. -/
theorem bipartiteIC_no_monogamy_at_tsirelson :
    let α := 1 / Real.sqrt 2
    let γ := 1 - 1 / Real.sqrt 2
    let p := isotropicBox3 α γ
    IsTripartiteCorr p ∧
      IsNoSignaling3 p ∧
      chshAB p = tsirelsonBound ∧
      chshBE p = nsMonogamyBound tsirelsonBound ∧
      (∀ w : Wiring, chshValue (wiredCorrelation w p) ≤ tsirelsonBound) ∧
      (∀ bp w, chshValue (wiredCorrelationBipartition bp w p) ≤ tsirelsonBound) ∧
      (∀ bp w (hq : IsBipartiteCorr (wiredCorrelationBipartition bp w p)),
        BipartiteProtocolIC (wiredCorrelationBipartition bp w p) hq) ∧
      (∀ bp w (hq : IsBipartiteCorr (swapBipartiteParties (wiredCorrelationBipartition bp w p))),
        BipartiteProtocolIC (swapBipartiteParties (wiredCorrelationBipartition bp w p)) hq) ∧
      chshBE p > quantumMonogamyBound tsirelsonBound ∧
      ¬ diqkdSecurityCond nsMonogamyBound tsirelsonBound := by
  intro α γ p
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_gt1 : 1 < Real.sqrt 2 := by nlinarith [hsqrt.le, hsq2]
  have hα0 : 0 ≤ α := by positivity
  have hγ0 : 0 ≤ γ := sub_nonneg.mpr ((div_le_one hsqrt).mpr hsqrt_gt1.le)
  have hγ_le : γ ≤ 1 / Real.sqrt 2 := by
    rw [le_div_iff₀ hsqrt]; dsimp [γ]; rw [sub_mul, one_mul, div_mul_cancel₀ _ hsqrt.ne']
    nlinarith [hsq2]
  have hsum : α + γ ≤ 1 := by dsimp [α, γ]; linarith
  have hBE : chshBE p = nsMonogamyBound tsirelsonBound := by
    dsimp [p, α, γ]; rw [chshBE_isotropicBox3, nsMonogamyBound_def, tsirelsonBound_def]; ring
  have hts_eq : (1 + α) / 2 = tsirelsonBound := by rw [tsirelsonBound_def]
  have hts_ge : 3 / 4 ≤ tsirelsonBound := by linarith [tsirelsonBound_bounds.1]
  have hbp : ∀ bp w, chshValue (wiredCorrelationBipartition bp w p) ≤ tsirelsonBound :=
    fun bp w ↦ (chshValue_wiredCorrelationBipartition_le hα0 hγ0 hsum bp w).trans
      (by rw [max_eq_left hγ_le, hts_eq]; exact max_le hts_ge le_rfl)
  have hq : chshBE p > quantumMonogamyBound tsirelsonBound := by
    rw [hBE, nsMonogamyBound_def, quantumMonogamyBound_def, tsirelsonBound_def]
    rw [show 1 / 8 - ((1 + 1 / Real.sqrt 2) / 2 - 1 / 2) ^ 2 = 0 by
        have : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, hsq2]
        nlinarith,
      Real.sqrt_zero, add_zero]
    linarith [show 1 / Real.sqrt 2 < 1 from (div_lt_one hsqrt).mpr hsqrt_gt1]
  have hsec : ¬ diqkdSecurityCond nsMonogamyBound tsirelsonBound := by
    rw [diqkdSecurityCond_iff, not_lt]; have hb := tsirelsonBound_bounds
    have hbit_gt : (1 / 2 : ℝ) < bitEntropy tsirelsonBound :=
      bitEntropy_six_sevenths_gt_half.trans (by
        rw [bitEntropy_def, bitEntropy_def]; exact Real.qaryEntropyBase_strictAntiOn (by decide)
          ⟨by norm_num; linarith [hb.1], by linarith [hb.2]⟩ ⟨by norm_num, by norm_num⟩ hb.2)
    have hrhs_eq : 3 - 4 * nsMonogamyBound tsirelsonBound = Real.sqrt 2 - 1 := by
      rw [nsMonogamyBound_def, tsirelsonBound_def]
      have hmul : 2 / Real.sqrt 2 = Real.sqrt 2 := by
        rw [div_eq_iff hsqrt.ne', Real.mul_self_sqrt (by norm_num)]
      linarith [show 3 - 4 * (3 / 2 - (1 + 1 / Real.sqrt 2) / 2) = 2 / Real.sqrt 2 - 1 by ring]
    have hsqrt_lt : Real.sqrt 2 < 3 / 2 := by nlinarith [hsqrt.le, hsq2]
    linarith
  exact ⟨isTripartiteCorr_isotropicBox3 hα0 hγ0 hsum, isNoSignaling3_isotropicBox3 α γ,
    by dsimp [p]; rw [chshAB_isotropicBox3, tsirelsonBound_def], hBE,
    fun w ↦ (chshValue_wiredCorrelation_slice_le hα0 hγ0 hsum w).trans
      (by rw [hts_eq]; exact max_le hts_ge le_rfl), hbp,
    fun bp w hq ↦ bipartiteProtocolIC_wiredCorrelationBipartition_pentagon
      hα0 hγ0 le_rfl hγ_le hsum bp w hq,
    fun bp w hq ↦ bipartiteProtocolIC_swap_wiredCorrelationBipartition_pentagon
      hα0 hγ0 le_rfl hγ_le hsum bp w hq, hq, hsec⟩

end BipartiteMonogamyCurve

end Papers.arxiv_2405_20115

end
