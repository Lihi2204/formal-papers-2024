module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allan John Gerrard, Kohei Motegi, Kazumitsu
   Sakai, "Higher rank elliptic partition functions and multisymmetric elliptic functions",
   arXiv:2412.13561 (v1), https://arxiv.org/abs/2412.13561, DOI:
   https://doi.org/10.1016/j.nuclphysb.2025.116805. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_13561.MultiLayerPsi
public import Papers.arxiv_2412_13561.LabelTransitions
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Multi-Layer Partition Function Recursions and Initial Conditions

Proves the Case A hook-freezing recursions (`multiLayerPsiColor_caseA_succ`,
`multiLayerPsiColor_caseA_zero`), initial-condition reductions (`multiLayerPsiColor_initCond`,
`multiLayerPsiColor_zero_initCond`), empty-top-layer reductions (`multiLayerPsiColor_topZero`,
`multiLayerPsiColor_zero_topZero`), and their Foda--Manabe label wrappers (`multiLayerPsi_caseB`,
`multiLayerPsi_caseA_succ`, `multiLayerPsi_caseA_zero`, `multiLayerPsi_initCond`,
`multiLayerPsi_zero_initCond`, `multiLayerPsi_topZero`, `multiLayerPsi_zero_topZero`).
-/

public section
open scoped BigOperators
namespace Papers.arxiv_2412_13561

section PrivateHelpers

private theorem sum_fin_snoc_equiv {K : Type*} [AddCommMonoid K] {n : ℕ} {α : Type*}
    [Fintype α] (g : (Fin (n + 1) → α) → K) :
    (∑ f : Fin (n + 1) → α, g f) = ∑ init : Fin n → α, ∑ x : α, g (Fin.snoc init x) := by
  let e : (Fin n → α) × α ≃ (Fin (n + 1) → α) :=
    { toFun := fun p ↦ Fin.snoc p.1 p.2
      invFun := fun f ↦ (Fin.init f, f (Fin.last n))
      left_inv := fun _ ↦ Prod.ext (by simp) (by simp)
      right_inv := Fin.snoc_init_self }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]; rfl

private theorem sum_pi_single_apply {K ι : Type*} [CommRing K] {n : ℕ}
    (f : ι → Fin n) (s : Finset ι) (γ : K) (l : Fin n) :
    (∑ i ∈ s, (Pi.single (f i) γ : Fin n → K)) l =
      ((s.filter fun i ↦ f i = l).card : K) * γ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Pi.add_apply, ih, Finset.filter_insert]
    by_cases hfa : f a = l
    · rw [ite_eq_left hfa, Finset.card_insert_of_notMem (fun h ↦ ha (Finset.mem_filter.mp h).1)]
      simp [hfa]; ring
    · rw [ite_eq_right hfa]; simp [Ne.symm hfa]

private theorem layerGrid_congr {K : Type*} [CommRing K] {N K1 K2 N1 N2 : ℕ}
    {R : K → K → (Fin N → K) → Matrix (Fin N × Fin N) (Fin N × Fin N) K} {γ : K}
    (hK : K1 = K2) (hN : N1 = N2)
    {z1 : Fin K1 → K} {z2 : Fin K2 → K}
    {w1 : Fin N1 → K} {w2 : Fin N2 → K} {lam1 lam2 : Fin N → K}
    {ai1 : Fin K1 → Fin N} {ai2 : Fin K2 → Fin N}
    {bi1 : Fin N1 → Fin N} {bi2 : Fin N2 → Fin N}
    {ao1 : Fin K1 → Fin N} {ao2 : Fin K2 → Fin N}
    {to1 : Fin N1 → Fin N} {to2 : Fin N2 → Fin N}
    (hz : ∀ a b, a.1 = b.1 → z1 a = z2 b) (hw : ∀ i j, i.1 = j.1 → w1 i = w2 j)
    (hlam : lam1 = lam2)
    (hai : ∀ a b, a.1 = b.1 → ai1 a = ai2 b) (hbi : ∀ i j, i.1 = j.1 → bi1 i = bi2 j)
    (hao : ∀ a b, a.1 = b.1 → ao1 a = ao2 b) (hto : ∀ i j, i.1 = j.1 → to1 i = to2 j) :
    layerGrid R γ z1 w1 lam1 ai1 bi1 ao1 to1 =
      layerGrid R γ z2 w2 lam2 ai2 bi2 ao2 to2 := by
  subst hK; subst hN; subst hlam
  obtain rfl : z1 = z2 := funext fun a ↦ hz a a rfl
  obtain rfl : w1 = w2 := funext fun i ↦ hw i i rfl
  obtain rfl : ai1 = ai2 := funext fun a ↦ hai a a rfl
  obtain rfl : bi1 = bi2 := funext fun i ↦ hbi i i rfl
  obtain rfl : ao1 = ao2 := funext fun a ↦ hao a a rfl
  obtain rfl : to1 = to2 := funext fun i ↦ hto i i rfl
  rfl

private theorem lowerLayersWeight_congr {K : Type*} [CommRing K] {N p : ℕ}
    {R : K → K → (Fin N → K) → Matrix (Fin N × Fin N) (Fin N × Fin N) K} {γ : K}
    {k1 k2 : Fin (p + 1) → ℕ} (hk : k1 = k2)
    {LI1 LI2 : Fin p → ℕ} (hLI : LI1 = LI2) {LII1 LII2 : Fin p → ℕ} (hLII : LII1 = LII2)
    {x1 : (q : Fin p) → Fin (k1 q.castSucc) → K}
    {x2 : (q : Fin p) → Fin (k2 q.castSucc) → K}
    {xt1 : Fin (k1 (Fin.last p)) → K} {xt2 : Fin (k2 (Fin.last p)) → K}
    {yI1 : (q : Fin p) → Fin (LI1 q) → K} {yI2 : (q : Fin p) → Fin (LI2 q) → K}
    {yII1 : (q : Fin p) → Fin (LII1 q) → K} {yII2 : (q : Fin p) → Fin (LII2 q) → K}
    {cI1 : (q : Fin p) → Fin (LI1 q) → Fin N} {cI2 : (q : Fin p) → Fin (LI2 q) → Fin N}
    {cII1 : (q : Fin p) → Fin (LII1 q) → Fin N} {cII2 : (q : Fin p) → Fin (LII2 q) → Fin N}
    {rc1 rc2 : Fin p → Fin N} {li1 : Fin (k1 0) → Fin N} {li2 : Fin (k2 0) → Fin N}
    {lam1 lam2 : Fin N → K}
    {bt1 : Fin (k1 (Fin.last p)) → Fin N} {bt2 : Fin (k2 (Fin.last p)) → Fin N}
    (hx : ∀ q a b, a.1 = b.1 → x1 q a = x2 q b)
    (hxt : ∀ a b, a.1 = b.1 → xt1 a = xt2 b)
    (hyI : ∀ q i j, i.1 = j.1 → yI1 q i = yI2 q j)
    (hyII : ∀ q i j, i.1 = j.1 → yII1 q i = yII2 q j)
    (hcI : ∀ q i j, i.1 = j.1 → cI1 q i = cI2 q j)
    (hcII : ∀ q i j, i.1 = j.1 → cII1 q i = cII2 q j)
    (hrc : rc1 = rc2) (hli : ∀ a b, a.1 = b.1 → li1 a = li2 b)
    (hlam : lam1 = lam2) (hbt : ∀ a b, a.1 = b.1 → bt1 a = bt2 b) :
    lowerLayersWeight R γ p k1 LI1 LII1 x1 xt1 yI1 yII1 cI1 cII1 rc1 li1 lam1 bt1 =
      lowerLayersWeight R γ p k2 LI2 LII2 x2 xt2 yI2 yII2 cI2 cII2 rc2 li2 lam2 bt2 := by
  subst hk; subst hLI; subst hLII; subst hrc; subst hlam
  obtain rfl : x1 = x2 := funext fun q ↦ funext fun a ↦ hx q a a rfl
  obtain rfl : xt1 = xt2 := funext fun a ↦ hxt a a rfl
  obtain rfl : yI1 = yI2 := funext fun q ↦ funext fun i ↦ hyI q i i rfl
  obtain rfl : yII1 = yII2 := funext fun q ↦ funext fun i ↦ hyII q i i rfl
  obtain rfl : cI1 = cI2 := funext fun q ↦ funext fun i ↦ hcI q i i rfl
  obtain rfl : cII1 = cII2 := funext fun q ↦ funext fun i ↦ hcII q i i rfl
  obtain rfl : li1 = li2 := funext fun a ↦ hli a a rfl
  obtain rfl : bt1 = bt2 := funext fun a ↦ hbt a a rfl; rfl

private theorem multiLayerPsiColor_congr {K : Type*} [CommRing K] {m : ℕ}
    {R : K → K → (Fin (m + 2) → K) →
      Matrix (Fin (m + 2) × Fin (m + 2)) (Fin (m + 2) × Fin (m + 2)) K} {γ : K}
    {k1 k2 : Fin (m + 1) → ℕ} (hk : k1 = k2)
    {LI1 LI2 : Fin m → ℕ} (hLI : LI1 = LI2) {LII1 LII2 : Fin m → ℕ} (hLII : LII1 = LII2)
    {L1 L2 : ℕ} (hL : L1 = L2)
    {x1 : (p : Fin (m + 1)) → Fin (k1 p) → K} {x2 : (p : Fin (m + 1)) → Fin (k2 p) → K}
    {yI1 : (q : Fin m) → Fin (LI1 q) → K} {yI2 : (q : Fin m) → Fin (LI2 q) → K}
    {yII1 : (q : Fin m) → Fin (LII1 q) → K} {yII2 : (q : Fin m) → Fin (LII2 q) → K}
    {yt1 : Fin L1 → K} {yt2 : Fin L2 → K}
    {cI1 : (q : Fin m) → Fin (LI1 q) → Fin (m + 2)}
    {cI2 : (q : Fin m) → Fin (LI2 q) → Fin (m + 2)}
    {cII1 : (q : Fin m) → Fin (LII1 q) → Fin (m + 2)}
    {cII2 : (q : Fin m) → Fin (LII2 q) → Fin (m + 2)}
    {ct1 : Fin L1 → Fin (m + 2)} {ct2 : Fin L2 → Fin (m + 2)} {lam1 lam2 : Fin (m + 2) → K}
    (hx : ∀ p a b, a.1 = b.1 → x1 p a = x2 p b)
    (hyI : ∀ q i j, i.1 = j.1 → yI1 q i = yI2 q j)
    (hyII : ∀ q i j, i.1 = j.1 → yII1 q i = yII2 q j)
    (hyt : ∀ i j, i.1 = j.1 → yt1 i = yt2 j)
    (hcI : ∀ q i j, i.1 = j.1 → cI1 q i = cI2 q j)
    (hcII : ∀ q i j, i.1 = j.1 → cII1 q i = cII2 q j)
    (hct : ∀ i j, i.1 = j.1 → ct1 i = ct2 j)
    (hlam : lam1 = lam2) :
    multiLayerPsiColor R γ k1 LI1 LII1 L1 x1 yI1 yII1 yt1 cI1 cII1 ct1 lam1 =
      multiLayerPsiColor R γ k2 LI2 LII2 L2 x2 yI2 yII2 yt2 cI2 cII2 ct2 lam2 := by
  subst hk; subst hLI; subst hLII; subst hL; subst hlam
  obtain rfl : x1 = x2 := funext fun p ↦ funext fun a ↦ hx p a a rfl
  obtain rfl : yI1 = yI2 := funext fun q ↦ funext fun i ↦ hyI q i i rfl
  obtain rfl : yII1 = yII2 := funext fun q ↦ funext fun i ↦ hyII q i i rfl
  obtain rfl : yt1 = yt2 := funext fun i ↦ hyt i i rfl
  obtain rfl : cI1 = cI2 := funext fun q ↦ funext fun i ↦ hcI q i i rfl
  obtain rfl : cII1 = cII2 := funext fun q ↦ funext fun i ↦ hcII q i i rfl
  obtain rfl : ct1 = ct2 := funext fun i ↦ hct i i rfl; rfl

private theorem mergedVarFin_caseA {α : Type*} {L1 k' L2 K1 K2 L2' : ℕ}
    (hK1 : K1 = k') (hK2 : K2 = k' + 1) (hL2 : L2' = L2 + 1)
    (vI : Fin L1 → α) (u1 : Fin K1 → α) (u2 : Fin K2 → α) (u_last : α)
    (vII1 : Fin L2' → α) (vII2 : Fin L2 → α)
    (hu : ∀ a : Fin k', u1 (Fin.cast hK1.symm a) = u2 (Fin.cast hK2.symm a.castSucc))
    (hu_last : u2 (Fin.cast hK2.symm (Fin.last k')) = u_last)
    (hv : ∀ idx : Fin (L2 + 1),
      vII1 (Fin.cast hL2.symm idx) = Fin.cons (α := fun _ ↦ α) u_last vII2 idx)
    (i : Fin (L1 + K1 + L2')) :
    mergedVarFin vI u1 vII1 i = mergedVarFin vI u2 vII2 (Fin.cast (by omega) i) := by
  subst hK1; subst hK2; subst hL2; simp only [mergedVarFin_def, Fin.val_cast]
  by_cases h1 : i.1 < L1
  · simp [h1]
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : i.1 < L1 + K1
    · have h2' : i.1 < L1 + (K1 + 1) := by omega
      simp only [h2, h2', ↓reduceDIte]; exact hu ⟨i.1 - L1, by omega⟩
    · simp only [h2, ↓reduceDIte]
      by_cases h3 : i.1 < L1 + (K1 + 1)
      · have hidx : i.1 - (L1 + K1) = 0 := by omega
        have h0 := hv 0; rw [Fin.cons_zero] at h0; simp only [h3, ↓reduceDIte]
        exact (congrArg vII1 (Fin.ext (by simp [hidx]))).trans
          (h0.trans (hu_last.symm.trans (congrArg u2 (Fin.ext (by simp; omega)))))
      · have hlt : i.1 - (L1 + K1) - 1 < L2 := by omega
        have hs := hv (⟨i.1 - (L1 + K1) - 1, hlt⟩ : Fin L2).succ; rw [Fin.cons_succ] at hs
        simp only [h3, ↓reduceDIte]
        exact (congrArg vII1 (Fin.ext (by simp; omega))).trans
          (hs.trans (congrArg vII2 (Fin.ext (by simp; omega))))

private theorem mergedVarFin_initCond_apply {α : Type*} {L1 K2 L2 Ltop : ℕ}
    (hK2 : K2 = 1) (hLtop : Ltop = L1 + 1 + L2)
    (vI : Fin L1 → α) (u : Fin K2 → α) (vII : Fin L2 → α) (vI' : Fin L1 → α) (u0 : α)
    (vII' : Fin L2 → α) (hvI : ∀ j, vI j = vI' j) (hu : u (Fin.cast hK2.symm 0) = u0)
    (hvII : ∀ j, vII j = vII' j) (i : Fin (L1 + K2 + L2)) :
    mergedVarFin vI u vII i =
      mergedVarFin vI' (fun _ : Fin 1 ↦ u0) vII' (Fin.cast (by omega) i) := by
  subst hK2; subst hLtop; simp only [mergedVarFin_def, Fin.val_cast]
  by_cases h1 : i.1 < L1
  · simp [h1, hvI]
  · by_cases h2 : i.1 < L1 + 1
    · simp only [h1, h2, ↓reduceDIte]; exact (congrArg u (Fin.ext (by simp; omega))).trans hu
    · simp only [h1, h2, ↓reduceDIte]; exact hvII _

private theorem mergedVarFin_topZero_apply {α : Type*} {L1 K2 L2 Ltop : ℕ}
    (hK2 : K2 = 0) (hLtop : Ltop = L1 + L2)
    (vI : Fin L1 → α) (u : Fin K2 → α) (vII : Fin L2 → α) (vI' : Fin L1 → α) (vII' : Fin L2 → α)
    (hvI : ∀ j, vI j = vI' j) (hvII : ∀ j, vII j = vII' j) (i : Fin (L1 + K2 + L2)) :
    mergedVarFin vI u vII i =
      mergedVarFin vI' Fin.elim0 vII' (Fin.cast (by omega) i) := by
  subst hK2; subst hLtop; simp only [mergedVarFin_def, Fin.val_cast]
  by_cases h1 : i.1 < L1
  · simp [h1, hvI]
  · have h2 : ¬ i.1 < L1 + 0 := by omega
    simp only [h1, h2, ↓reduceDIte]; exact hvII _

private theorem fin_init_add_left_sum_eq_shiftedLambdaOfColor {K : Type*} [AddCommGroup K]
    {m' : ℕ} (L_I L_II : Fin (m' + 1) → ℕ) (L_top : ℕ) (I : Fin (m' + 2) → Finset ℕ)
    (lam : Fin (m' + 3) → K) (γ : K) :
    Fin.init (lam + ∑ j : Fin (L_I (Fin.last m')),
        Pi.single (colorOfLabel L_I L_II L_top I (leftSiteCoord L_I (Fin.last m') j)) γ) =
      fun j : Fin (m' + 2) ↦
        shiftedLambdaOfColor γ L_I (colorOfLabel L_I L_II L_top I) lam (Fin.last m').castSucc
          j.castSucc := by
  ext j; rw [Fin.init_def, shiftedLambdaOfColor_def, shiftedLambda_castSucc_eq, Fin.succ_last,
    shiftedLambda_last]

private theorem topSiteCoord_last_eq_topRightCoord {m : ℕ} (L_I : Fin m → ℕ) (L' : ℕ) :
    topSiteCoord L_I (Fin.last L') = topRightCoord L_I (L' + 1) := by
  rw [topSiteCoord_def, leftOffset_last, topRightCoord_def, Fin.val_last]; omega

private theorem topSiteCoord_castSucc {m : ℕ} (L_I : Fin m → ℕ) (L' : ℕ) (j : Fin L') :
    topSiteCoord L_I j.castSucc = topSiteCoord L_I j := by
  rw [topSiteCoord_def, topSiteCoord_def, Fin.val_castSucc]

private theorem leftOffset_last_succ {m' : ℕ} (L_I : Fin (m' + 1) → ℕ) :
    leftOffset L_I (Fin.last m').castSucc + L_I (Fin.last m') = ∑ q : Fin (m' + 1), L_I q := by
  rw [← leftOffset_succ, Fin.succ_last, leftOffset_last]

private theorem sum_gt_last_eq_zero {m' : ℕ} (f : Fin (m' + 1) → ℕ) :
    (∑ a : Fin (m' + 1), if Fin.last m' < a then f a else 0) = 0 :=
  Finset.sum_eq_zero fun a _ ↦ ite_eq_right (not_lt_of_ge (Fin.le_last a))

private theorem sum_gt_castSucc_eq {m' : ℕ} (f : Fin (m' + 1) → ℕ) (q : Fin m') :
    (∑ a : Fin (m' + 1), if q.castSucc < a then f a else 0) =
      (∑ a : Fin m', if q < a then f a.castSucc else 0) + f (Fin.last m') := by
  rw [Fin.sum_univ_castSucc, ite_eq_left (Fin.castSucc_lt_last q)]; congr 1

private theorem rightSiteCoord_caseAL_II_last_zero {m' : ℕ} (L_I L_II : Fin (m' + 1) → ℕ)
    (L' : ℕ) :
    rightSiteCoord L_I (caseAL_II L_II) L' (Fin.last m')
        (Fin.cast (caseAL_II_last L_II).symm 0) = topRightCoord L_I (L' + 1) := by
  rw [rightSiteCoord_def, topRightCoord_def, Fin.val_cast, Fin.val_zero, sum_gt_last_eq_zero]; omega

private theorem rightSiteCoord_caseAL_II_last_succ {m' : ℕ} (L_I L_II : Fin (m' + 1) → ℕ)
    (L' : ℕ) (j : Fin (L_II (Fin.last m'))) :
    rightSiteCoord L_I (caseAL_II L_II) L' (Fin.last m')
        (Fin.cast (caseAL_II_last L_II).symm j.succ) =
      rightSiteCoord L_I L_II (L' + 1) (Fin.last m') j := by
  rw [rightSiteCoord_def, rightSiteCoord_def, Fin.val_cast, Fin.val_succ,
    sum_gt_last_eq_zero, sum_gt_last_eq_zero]; omega

private theorem rightSiteCoord_caseAL_II_castSucc {m' : ℕ} (L_I L_II : Fin (m' + 1) → ℕ)
    (L' : ℕ) (q : Fin m') (idx : Fin (L_II q.castSucc)) :
    rightSiteCoord L_I (caseAL_II L_II) L' q.castSucc
        (Fin.cast (caseAL_II_of_ne L_II (Fin.castSucc_lt_last q).ne).symm idx) =
      rightSiteCoord L_I L_II (L' + 1) q.castSucc idx := by
  rw [rightSiteCoord_def, rightSiteCoord_def, Fin.val_cast,
    sum_gt_castSucc_eq (caseAL_II L_II) q, sum_gt_castSucc_eq L_II q, caseAL_II_last]
  have hsum : (∑ a : Fin m', if q < a then caseAL_II L_II a.castSucc else 0) =
      ∑ a : Fin m', if q < a then L_II a.castSucc else 0 :=
    Finset.sum_congr rfl fun a _ ↦ by
      split_ifs
      · exact caseAL_II_of_ne L_II (Fin.castSucc_lt_last a).ne
      · rfl
  rw [hsum]; omega

private theorem rightSiteCoord_caseB_eq {m : ℕ} (L_I L_II : Fin m → ℕ) (L' : ℕ) (q : Fin m)
    (idx : Fin (L_II q)) :
    rightSiteCoord L_I L_II L' q idx =
      shiftAfter (topRightCoord L_I (L' + 1)) (rightSiteCoord L_I L_II (L' + 1) q idx) := by
  have hgt : topRightCoord L_I (L' + 1) < rightSiteCoord L_I L_II (L' + 1) q idx := by
    rw [topRightCoord_def, rightSiteCoord_def]; omega
  rw [shiftAfter_of_gt hgt, rightSiteCoord_def, rightSiteCoord_def]; omega

private theorem rightSiteCoord_initCond_eq {m' : ℕ} (L_I L_II : Fin (m' + 1) → ℕ) (L' : ℕ)
    (q : Fin m') (idx : Fin (L_II q.castSucc)) :
    rightSiteCoord (initL_I L_I) (initL_II L_II) (initL_top L_I L_II) q
        (Fin.cast (initL_II_apply L_II q).symm idx) =
      initShift (topRightCoord L_I (L' + 1)) (L' + 1)
        (rightSiteCoord L_I L_II (L' + 1) q.castSucc idx) := by
  have hge : topRightCoord L_I (L' + 1) ≤ rightSiteCoord L_I L_II (L' + 1) q.castSucc idx := by
    rw [topRightCoord_def, rightSiteCoord_def]; omega
  rw [initShift_of_ge hge, rightSiteCoord_def, rightSiteCoord_def, initL_top_def, Fin.val_cast,
    Fin.sum_univ_castSucc (f := L_I), sum_gt_castSucc_eq L_II q]
  simp only [initL_I_apply, initL_II_apply]; omega

private theorem rightSiteCoord_topZero_eq {m' : ℕ} (L_I L_II : Fin (m' + 1) → ℕ)
    (q : Fin m') (idx : Fin (L_II q.castSucc)) :
    rightSiteCoord (initL_I L_I) (initL_II L_II) (topZeroL_top L_I L_II) q
        (Fin.cast (initL_II_apply L_II q).symm idx) =
      rightSiteCoord L_I L_II 0 q.castSucc idx := by
  rw [rightSiteCoord_def, rightSiteCoord_def, topZeroL_top_def, Fin.val_cast,
    Fin.sum_univ_castSucc (f := L_I), sum_gt_castSucc_eq L_II q]
  simp only [initL_I_apply, initL_II_apply]; omega

end PrivateHelpers

section SiteColorHelpers

/-- Any left-site coordinate in layer `q : Fin (m' + 1)` has Foda--Manabe color strictly below
the top color `Fin.last (m' + 2)`. -/
theorem colorOfLabel_leftSiteCoord_ne_last {m' : ℕ}
    (L_I L_II : Fin (m' + 1) → ℕ) (L_top : ℕ) (I : Fin (m' + 2) → Finset ℕ)
    (q : Fin (m' + 1)) (idx : Fin (L_I q)) :
    colorOfLabel L_I L_II L_top I (leftSiteCoord L_I q idx) ≠ Fin.last (m' + 2) := by
  have hub := colorOfLabel_le_coordLayer_succ L_I L_II L_top I (leftSiteCoord L_I q idx)
  rw [coordLayer_leftSiteCoord, Fin.val_castSucc] at hub
  intro h; rw [h, Fin.val_last] at hub; have := q.2; omega

/-- Any right-site coordinate in layer `q : Fin (m' + 1)` has Foda--Manabe color strictly below
the top color `Fin.last (m' + 2)`. -/
theorem colorOfLabel_rightSiteCoord_ne_last {m' : ℕ}
    (L_I L_II : Fin (m' + 1) → ℕ) (L_top : ℕ) (I : Fin (m' + 2) → Finset ℕ)
    (q : Fin (m' + 1)) (idx : Fin (L_II q)) :
    colorOfLabel L_I L_II L_top I (rightSiteCoord L_I L_II L_top q idx) ≠ Fin.last (m' + 2) := by
  have hub := colorOfLabel_le_coordLayer_succ L_I L_II L_top I
    (rightSiteCoord L_I L_II L_top q idx)
  rw [coordLayer_rightSiteCoord, Fin.val_castSucc] at hub
  intro h; rw [h, Fin.val_last] at hub; have := q.2; omega

/-- Expresses the prefix-shifted Case A column parameter `Λ` componentwise in terms of the
dynamical counting symbol $C^{(M)}(L^{\mathrm{I}}, l)$. -/
theorem topPrefixLambda_apply {K : Type*} [CommRing K] {m : ℕ} (L_I L_II : Fin m → ℕ) (L' : ℕ)
    (col : ℕ → Fin (m + 2)) (lam : Fin (m + 2) → K) (γ : K) (l : Fin (m + 2)) :
    (lam - ∑ j : Fin L', (Pi.single (col (topSiteCoord L_I j.castSucc)) γ : Fin (m + 2) → K)) l =
      lam l -
        (colorCount L_I L_II (L' + 1) col (Fin.last m) (topRightCoord L_I (L' + 1)) l : K) * γ +
        if l = col (topSiteCoord L_I (Fin.last L')) then γ else 0 := by
  rw [Pi.sub_apply, sum_pi_single_apply, colorCount_def]
  have hmem : ∀ j : Fin (L' + 1), topSiteCoord L_I j ∈ hatI L_I L_II (L' + 1) (Fin.last m) := by
    intro j; rw [hatI_last, Finset.mem_Icc, topSiteCoord_def, leftOffset_last, topRightCoord_def]
    omega
  have hcard :
      ((hatI L_I L_II (L' + 1) (Fin.last m)).filter
          fun j ↦ j ≤ topRightCoord L_I (L' + 1) ∧ col j = l).card =
        (Finset.univ.filter fun j : Fin (L' + 1) ↦ col (topSiteCoord L_I j) = l).card := by
    symm; refine Finset.card_bij (fun j _ ↦ topSiteCoord L_I j) ?_ ?_ ?_
    · intro j hj
      have hj_le : topSiteCoord L_I j ≤ topRightCoord L_I (L' + 1) := by
        rw [topSiteCoord_def, leftOffset_last, topRightCoord_def]; omega
      exact Finset.mem_filter.mpr ⟨hmem j, hj_le, (Finset.mem_filter.mp hj).2⟩
    · intro j₁ _ j₂ _ h; rw [topSiteCoord_def, topSiteCoord_def] at h; exact Fin.ext (by omega)
    · intro r hr
      have hr1 := (Finset.mem_filter.mp hr).1
      rw [hatI_last, Finset.mem_Icc, leftOffset_last, topRightCoord_def] at hr1
      refine ⟨⟨r - (∑ q : Fin m, L_I q + 1), by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, topSiteCoord_def, leftOffset_last]
        rw [show ∑ q : Fin m, L_I q + (r - (∑ q : Fin m, L_I q + 1)) + 1 = r by omega]
        exact (Finset.mem_filter.mp hr).2.2
      · simp only [topSiteCoord_def, leftOffset_last]; omega
  have hsplit : (Finset.univ.filter fun j : Fin (L' + 1) ↦ col (topSiteCoord L_I j) = l).card =
      (Finset.univ.filter fun j : Fin L' ↦ col (topSiteCoord L_I j.castSucc) = l).card +
        if l = col (topSiteCoord L_I (Fin.last L')) then 1 else 0 := by
    simp only [Finset.card_filter, Fin.sum_univ_castSucc, eq_comm]
  rw [hcard, hsplit]; split_ifs <;> push_cast <;> ring

end SiteColorHelpers

section ColorRecursions

variable {K : Type*} [CommRing K]

/-- Case A hook-freezing recursion for `multiLayerPsiColor` with `m = m' + 1` layers. -/
theorem multiLayerPsiColor_caseA_succ {m' : ℕ}
    {R : K → K → (Fin (m' + 3) → K) →
      Matrix (Fin (m' + 3) × Fin (m' + 3)) (Fin (m' + 3) × Fin (m' + 3)) K} {γ : K}
    (hIce : IsIceVertex R) (k : Fin (m' + 2) → ℕ) (k' : ℕ)
    (hk : k (Fin.last (m' + 1)) = k' + 1) (L_I L_II : Fin (m' + 1) → ℕ) (L' : ℕ)
    (x : (p : Fin (m' + 2)) → Fin (k p) → K) (y_I : (q : Fin (m' + 1)) → Fin (L_I q) → K)
    (y_II : (q : Fin (m' + 1)) → Fin (L_II q) → K) (y_top : Fin (L' + 1) → K)
    (col_I : (q : Fin (m' + 1)) → Fin (L_I q) → Fin (m' + 3))
    (col_II : (q : Fin (m' + 1)) → Fin (L_II q) → Fin (m' + 3))
    (col_top : Fin (L' + 1) → Fin (m' + 3)) (lam : Fin (m' + 3) → K)
    (hc : col_top (Fin.last L') ≠ Fin.last (m' + 2))
    (hVanish : ∀ Λ', R (x (Fin.last (m' + 1)) (Fin.cast hk.symm (Fin.last k')))
      (y_top (Fin.last L')) Λ' (Fin.last (m' + 2), Fin.last (m' + 2))
      (Fin.last (m' + 2), Fin.last (m' + 2)) = 0)
    (kNew : Fin (m' + 2) → ℕ) (hkNew_last : kNew (Fin.last (m' + 1)) = k')
    (hkNew_cast : ∀ q : Fin (m' + 1), kNew q.castSucc = k q.castSucc)
    (L_IINew : Fin (m' + 1) → ℕ)
    (hLII_last : L_IINew (Fin.last m') = L_II (Fin.last m') + 1)
    (hLII_cast : ∀ q : Fin m', L_IINew q.castSucc = L_II q.castSucc)
    (xNew : (p : Fin (m' + 2)) → Fin (kNew p) → K)
    (hxNew_last : ∀ a : Fin k',
      xNew (Fin.last (m' + 1)) (Fin.cast hkNew_last.symm a) =
        x (Fin.last (m' + 1)) (Fin.cast hk.symm a.castSucc))
    (hxNew_cast : ∀ (q : Fin (m' + 1)) (a : Fin (k q.castSucc)),
      xNew q.castSucc (Fin.cast (hkNew_cast q).symm a) = x q.castSucc a)
    (y_IINew : (q : Fin (m' + 1)) → Fin (L_IINew q) → K)
    (hyII_last : ∀ idx : Fin (L_II (Fin.last m') + 1),
      y_IINew (Fin.last m') (Fin.cast hLII_last.symm idx) =
        Fin.cons (α := fun _ ↦ K) (x (Fin.last (m' + 1)) (Fin.cast hk.symm (Fin.last k')))
          (y_II (Fin.last m')) idx)
    (hyII_cast : ∀ (q : Fin m') (idx : Fin (L_II q.castSucc)),
      y_IINew q.castSucc (Fin.cast (hLII_cast q).symm idx) = y_II q.castSucc idx)
    (col_IINew : (q : Fin (m' + 1)) → Fin (L_IINew q) → Fin (m' + 3))
    (hcolII_last : ∀ idx : Fin (L_II (Fin.last m') + 1),
      col_IINew (Fin.last m') (Fin.cast hLII_last.symm idx) =
        Fin.cons (α := fun _ ↦ Fin (m' + 3)) (col_top (Fin.last L'))
          (col_II (Fin.last m')) idx)
    (hcolII_cast : ∀ (q : Fin m') (idx : Fin (L_II q.castSucc)),
      col_IINew q.castSucc (Fin.cast (hLII_cast q).symm idx) = col_II q.castSucc idx) :
    let M1 := Fin.last (m' + 2)
    let c := col_top (Fin.last L')
    let Λ := lam - ∑ j : Fin L', Pi.single (col_top j.castSucc) γ
    let zM : Fin (k' + 1) → K := x (Fin.last (m' + 1)) ∘ Fin.cast hk.symm
    multiLayerPsiColor R γ k L_I L_II (L' + 1) x y_I y_II y_top col_I col_II col_top lam =
      (∏ j : Fin L',
          R (zM (Fin.last k')) (y_top j.castSucc)
            (Λ + ((L' : ℤ) - (k' : ℤ) - (j.1 : ℤ)) • Pi.single M1 γ) (c, M1) (c, M1)) *
        (∏ a : Fin k', R (zM a.castSucc) (y_top (Fin.last L'))
          (Λ - a.1 • Pi.single M1 γ) (M1, c) (M1, c)) *
        R (zM (Fin.last k')) (y_top (Fin.last L')) (Λ - k' • Pi.single M1 γ) (M1, c) (c, M1) *
        multiLayerPsiColor R γ kNew L_I L_IINew L' xNew y_I y_IINew (Fin.init y_top) col_I
          col_IINew (Fin.init col_top) lam := by
  dsimp only
  let M1 := Fin.last (m' + 2); let c := col_top (Fin.last L')
  let Λ := lam - ∑ j : Fin L', Pi.single (col_top j.castSucc) γ
  let zM : Fin (k' + 1) → K := x (Fin.last (m' + 1)) ∘ Fin.cast hk.symm
  let eK : Fin (k' + 1) ≃ Fin (k (Fin.last (m' + 1))) := (Fin.castOrderIso hk.symm).toEquiv
  let eB1 : (Fin (k' + 1) → Fin (m' + 3)) ≃ (Fin (k (Fin.last (m' + 1))) → Fin (m' + 3)) :=
    Equiv.arrowCongr eK (Equiv.refl _)
  rw [multiLayerPsiColor_caseA_sum hIce k L_I L_II L' x y_I y_II y_top col_I col_II col_top lam hc,
    ← Equiv.sum_comp eK]
  have hcw : ∀ l : Fin (k' + 1),
      colWeight R γ (x (Fin.last (m' + 1))) (y_top (Fin.last L'))
          (lam - ∑ j : Fin L', Pi.single (col_top j.castSucc) γ) (col_top (Fin.last L')) (eK l) =
        colWeight R γ zM (y_top (Fin.last L')) Λ c l := fun l ↦ by
    rw [colWeight_def, colWeight_def, ← Equiv.prod_comp eK]
    exact Finset.prod_congr rfl fun a _ ↦ by simp [eK, zM, Λ, c, Fin.castOrderIso]
  conv_lhs =>
    arg 2; ext l; rw [hcw l, colWeight_last_of_vanish zM (y_top (Fin.last L')) Λ c l hVanish]
  rw [Finset.sum_eq_single (Fin.last k') (fun l _ hne ↦ by rw [ite_eq_right hne, mul_zero])
    (fun h ↦ absurd (Finset.mem_univ _) h), ite_eq_left rfl, ← Equiv.sum_comp eB1]
  have hterm1 : ∀ b : Fin (k' + 1) → Fin (m' + 3),
      lowerLayersWeight R γ (m' + 1) k L_I L_II (fun q ↦ x q.castSucc) (x (Fin.last (m' + 1)))
          y_I y_II col_I col_II (fun q ↦ q.succ.castSucc) (fun _ ↦ 0) lam (eB1 b) *
        layerGrid R γ (x (Fin.last (m' + 1))) (Fin.init y_top) lam (eB1 b) (fun _ ↦ M1)
          (fun a ↦ if a = eK (Fin.last k') then c else M1) (Fin.init col_top) =
      lowerLayersWeight R γ (m' + 1) k L_I L_II (fun q ↦ x q.castSucc) (x (Fin.last (m' + 1)))
          y_I y_II col_I col_II (fun q ↦ q.succ.castSucc) (fun _ ↦ 0) lam (b ∘ Fin.cast hk) *
        ((if b (Fin.last k') = c then 1 else 0) *
          (∏ j : Fin L', R (zM (Fin.last k')) ((Fin.init y_top) j)
            (lam - ∑ j : Fin L', Pi.single ((Fin.init col_top) j) γ +
              ((L' : ℤ) - (k' : ℤ) - (j.1 : ℤ)) • Pi.single M1 γ) (c, M1) (c, M1)) *
          layerGrid R γ (Fin.init zM) (Fin.init y_top) lam (Fin.init b) (fun _ ↦ M1)
            (fun _ ↦ M1) (Fin.init col_top)) := fun b ↦ by
    have heB : eB1 b = b ∘ Fin.cast hk := funext fun a ↦ by simp [eB1, eK, Fin.castOrderIso]
    have hlg0 : layerGrid R γ (x (Fin.last (m' + 1))) (Fin.init y_top) lam (b ∘ Fin.cast hk)
        (fun _ ↦ M1) (fun a ↦ if a = eK (Fin.last k') then c else M1) (Fin.init col_top) =
        layerGrid R γ zM (Fin.init y_top) lam b (fun _ ↦ M1)
          (fun a ↦ if a = Fin.last k' then c else M1) (Fin.init col_top) := by
      refine layerGrid_congr hk rfl ?_ ?_ rfl ?_ ?_ ?_ ?_
      · exact fun a b' hab ↦ congrArg (x (Fin.last (m' + 1))) (Fin.ext (by simp [hab]))
      · exact fun _ _ h ↦ by simp [Fin.ext h]
      · exact fun a b' hab ↦ congrArg b (Fin.ext (by simp [hab]))
      · exact fun _ _ _ ↦ rfl
      · exact fun a b' hab ↦ by simp [eK, Fin.ext_iff, hab]
      · exact fun _ _ h ↦ by simp [Fin.ext h]
    rw [heB]; congr 1
    rw [hlg0, layerGrid_hook_freeze hIce hc zM (Fin.init y_top) lam b (Fin.init col_top)]
  conv_lhs => arg 1; arg 2; ext b; rw [hterm1 b]
  rw [sum_fin_snoc_equiv]
  conv_lhs =>
    arg 1; arg 2; ext bendInit
    rw [Finset.sum_eq_single c (fun d _ hd ↦ by simp [Fin.snoc_last, hd])
      (fun h ↦ absurd (Finset.mem_univ c) h)]
    simp only [Fin.snoc_last, ↓reduceIte, one_mul, Fin.init_def, Fin.snoc_castSucc]
  have hpsi_rhs :
      multiLayerPsiColor R γ kNew L_I L_IINew L' xNew y_I y_IINew (Fin.init y_top) col_I
        col_IINew (Fin.init col_top) lam =
      ∑ bendInit : Fin k' → Fin (m' + 3),
        lowerLayersWeight R γ (m' + 1) k L_I L_II (fun q ↦ x q.castSucc) (x (Fin.last (m' + 1)))
            y_I y_II col_I col_II (fun q ↦ q.succ.castSucc) (fun _ ↦ 0) lam
            (Fin.snoc bendInit c ∘ Fin.cast hk) *
          layerGrid R γ (Fin.init zM) (Fin.init y_top) lam bendInit (fun _ ↦ M1) (fun _ ↦ M1)
            (Fin.init col_top) := by
    rw [multiLayerPsiColor_def]
    let eBNew : (Fin k' → Fin (m' + 3)) ≃ (Fin (kNew (Fin.last (m' + 1))) → Fin (m' + 3)) :=
      Equiv.arrowCongr (Fin.castOrderIso hkNew_last.symm).toEquiv (Equiv.refl _)
    rw [← Equiv.sum_comp eBNew]
    refine Finset.sum_congr rfl fun bendInit _ ↦ congrArg₂ (· * ·) ?_ ?_
    · rw [lowerLayersWeight_succ, lowerLayersWeight_succ]
      let eBP : (Fin (k (Fin.last m').castSucc) → Fin (m' + 3)) ≃
          (Fin (kNew (Fin.last m').castSucc) → Fin (m' + 3)) :=
        Equiv.arrowCongr (Fin.castOrderIso (hkNew_cast (Fin.last m')).symm).toEquiv (Equiv.refl _)
      rw [← Equiv.sum_comp eBP]; refine Finset.sum_congr rfl fun bp _ ↦ congrArg₂ (· * ·) ?_ ?_
      · refine lowerLayersWeight_congr (funext hkNew_cast) rfl (funext hLII_cast)
          ?_ ?_ ?_ ?_ ?_ ?_ rfl ?_ rfl ?_
        · exact fun q a b hab ↦ by
            rw [← hxNew_cast q.castSucc b]
            exact congrArg (xNew q.castSucc.castSucc) (Fin.ext hab)
        · exact fun a b hab ↦ by
            rw [← hxNew_cast (Fin.last m') b]
            exact congrArg (xNew (Fin.last m').castSucc) (Fin.ext hab)
        · exact fun _ _ _ h ↦ by simp [Fin.ext h]
        · exact fun q i j hij ↦ by
            rw [← hyII_cast q j]; exact congrArg (y_IINew q.castSucc) (Fin.ext hij)
        · exact fun _ _ _ h ↦ by simp [Fin.ext h]
        · exact fun q i j hij ↦ by
            rw [← hcolII_cast q j]; exact congrArg (col_IINew q.castSucc) (Fin.ext hij)
        · exact fun _ _ _ ↦ rfl
        · exact fun a b hab ↦ congrArg bp (Fin.ext (by simp [Fin.castOrderIso, hab]))
      · refine layerGrid_congr (hkNew_cast (Fin.last m'))
          (by rw [hkNew_last, hLII_last, hk]; omega) ?_ ?_ rfl ?_ ?_ ?_ ?_
        · exact fun a b hab ↦ by
            rw [← hxNew_cast (Fin.last m') b]
            exact congrArg (xNew (Fin.last m').castSucc) (Fin.ext hab)
        · exact fun i j hij ↦ (mergedVarFin_caseA hkNew_last hk hLII_last (y_I (Fin.last m'))
            (xNew (Fin.last (m' + 1))) (x (Fin.last (m' + 1))) _ (y_IINew (Fin.last m'))
            (y_II (Fin.last m')) hxNew_last rfl hyII_last i).trans
              (congrArg _ (Fin.ext (by simpa using hij)))
        · exact fun a b hab ↦ congrArg bp (Fin.ext (by simp [Fin.castOrderIso, hab]))
        · exact fun _ _ _ ↦ rfl
        · exact fun _ _ _ ↦ rfl
        · exact fun i j hij ↦ (mergedVarFin_caseA hkNew_last hk hLII_last (col_I (Fin.last m'))
            (fun a ↦ eBNew bendInit a) (Fin.snoc bendInit c ∘ Fin.cast hk) c
            (col_IINew (Fin.last m')) (col_II (Fin.last m'))
            (fun a ↦ by simp [eBNew, Fin.castOrderIso]) (by simp [Fin.snoc_last]) hcolII_last
            i).trans (congrArg _ (Fin.ext (by simpa using hij)))
    · refine layerGrid_congr hkNew_last rfl ?_ ?_ rfl ?_ ?_ ?_ ?_
      · exact fun a b hab ↦
          (congrArg (xNew (Fin.last (m' + 1))) (Fin.ext (by simp [hab]))).trans (hxNew_last b)
      · exact fun _ _ h ↦ by simp [Fin.ext h]
      · exact fun a b hab ↦ congrArg bendInit (Fin.ext (by simp [Fin.castOrderIso, hab]))
      · exact fun _ _ _ ↦ rfl
      · exact fun _ _ _ ↦ rfl
      · exact fun _ _ h ↦ by simp [Fin.ext h]
  rw [hpsi_rhs, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun bendInit _ ↦ ?_
  dsimp only [Λ, M1, c]; simp only [Fin.init_def]; ring

/-- Case A hook-freezing recursion for `multiLayerPsiColor` with `m = 0` (`1` layer,
$\mathfrak{gl}_2$). -/
theorem multiLayerPsiColor_caseA_zero
    {R : K → K → (Fin 2 → K) → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K} {γ : K}
    (hIce : IsIceVertex R) (k : Fin 1 → ℕ) (k' : ℕ) (hk : k 0 = k' + 1)
    (L_I L_II : Fin 0 → ℕ) (L' : ℕ) (x : (p : Fin 1) → Fin (k p) → K)
    (y_I : (q : Fin 0) → Fin (L_I q) → K) (y_II : (q : Fin 0) → Fin (L_II q) → K)
    (y_top : Fin (L' + 1) → K) (col_I : (q : Fin 0) → Fin (L_I q) → Fin 2)
    (col_II : (q : Fin 0) → Fin (L_II q) → Fin 2) (col_top : Fin (L' + 1) → Fin 2)
    (lam : Fin 2 → K) (hc : col_top (Fin.last L') ≠ Fin.last 1)
    (hVanish : ∀ Λ', R (x 0 (Fin.cast hk.symm (Fin.last k'))) (y_top (Fin.last L')) Λ'
      (1, 1) (1, 1) = 0)
    (kNew : Fin 1 → ℕ) (hkNew : kNew 0 = k') (xNew : (p : Fin 1) → Fin (kNew p) → K)
    (hxNew : ∀ a : Fin k', xNew 0 (Fin.cast hkNew.symm a) = x 0 (Fin.cast hk.symm a.castSucc)) :
    let c := col_top (Fin.last L')
    let Λ := lam - ∑ j : Fin L', Pi.single (col_top j.castSucc) γ
    let zM : Fin (k' + 1) → K := x 0 ∘ Fin.cast hk.symm
    multiLayerPsiColor R γ k L_I L_II (L' + 1) x y_I y_II y_top col_I col_II col_top lam =
      (∏ j : Fin L',
          R (zM (Fin.last k')) (y_top j.castSucc)
            (Λ + ((L' : ℤ) - (k' : ℤ) - (j.1 : ℤ)) • Pi.single 1 γ) (c, 1) (c, 1)) *
        (∏ a : Fin k', R (zM a.castSucc) (y_top (Fin.last L'))
          (Λ - a.1 • Pi.single 1 γ) (1, c) (1, c)) *
        R (zM (Fin.last k')) (y_top (Fin.last L')) (Λ - k' • Pi.single 1 γ) (1, c) (c, 1) *
        multiLayerPsiColor R γ kNew L_I L_II L' xNew y_I y_II (Fin.init y_top) col_I col_II
          (Fin.init col_top) lam := by
  dsimp only
  let c := col_top (Fin.last L')
  let Λ := lam - ∑ j : Fin L', Pi.single (col_top j.castSucc) γ
  let zM : Fin (k' + 1) → K := x 0 ∘ Fin.cast hk.symm
  have hc0 : c = 0 := Fin.ext (by have h2 := c.2; have : c.1 ≠ 1 := fun h ↦ hc (Fin.ext h); omega)
  let eK : Fin (k' + 1) ≃ Fin (k 0) := (Fin.castOrderIso hk.symm).toEquiv
  have hcw : ∀ l : Fin (k' + 1),
      colWeight R γ (x 0) (y_top (Fin.last L'))
          (lam - ∑ j : Fin L', Pi.single (col_top j.castSucc) γ) (col_top (Fin.last L')) (eK l) =
        colWeight R γ zM (y_top (Fin.last L')) Λ c l := fun l ↦ by
    rw [colWeight_def, colWeight_def, ← Equiv.prod_comp eK]
    exact Finset.prod_congr rfl fun a _ ↦ by simp [eK, zM, Λ, c, Fin.castOrderIso]
  rw [multiLayerPsiColor_caseA_sum hIce k L_I L_II L' x y_I y_II y_top col_I col_II col_top lam hc]
  change (∑ l : Fin (k 0), (∑ bend : Fin (k 0) → Fin 2,
      lowerLayersWeight R γ 0 k L_I L_II (fun q ↦ x q.castSucc) (x 0) y_I y_II col_I col_II
          (fun q ↦ q.succ.castSucc) (fun _ ↦ 0) lam bend *
        layerGrid R γ (x 0) (Fin.init y_top) lam bend (fun _ ↦ 1)
          (fun a ↦ if a = l then c else 1) (Fin.init col_top)) *
      colWeight R γ (x 0) (y_top (Fin.last L')) Λ c l) = _
  rw [← Equiv.sum_comp eK]
  conv_lhs =>
    arg 2; ext l; rw [hcw l, colWeight_last_of_vanish zM (y_top (Fin.last L')) Λ c l hVanish]
  rw [Finset.sum_eq_single (Fin.last k') (fun l _ hne ↦ by rw [ite_eq_right hne, mul_zero])
    (fun h ↦ absurd (Finset.mem_univ _) h), ite_eq_left rfl]
  conv_lhs => arg 1; arg 2; ext bend; rw [lowerLayersWeight_zero]
  rw [Finset.sum_eq_single (fun _ ↦ (0 : Fin 2))
    (fun b _ hb ↦ by rw [ite_eq_right (fun h ↦ hb (by simpa using h)), zero_mul])
    (fun h ↦ absurd (Finset.mem_univ _) h), ite_eq_left rfl, one_mul]
  have hlg1 : layerGrid R γ (x 0) (Fin.init y_top) lam (fun _ ↦ 0) (fun _ ↦ 1)
      (fun a ↦ if a = eK (Fin.last k') then c else 1) (Fin.init col_top) =
      layerGrid R γ zM (Fin.init y_top) lam (fun _ ↦ 0) (fun _ ↦ Fin.last 1)
        (fun a ↦ if a = Fin.last k' then c else Fin.last 1) (Fin.init col_top) := by
    refine layerGrid_congr hk rfl ?_ ?_ rfl ?_ ?_ ?_ ?_
    · exact fun a b hab ↦ congrArg (x 0) (Fin.ext (by simp [hab]))
    · exact fun _ _ h ↦ by simp [Fin.ext h]
    · exact fun _ _ _ ↦ rfl
    · exact fun _ _ _ ↦ rfl
    · exact fun a b hab ↦ by simp [eK, Fin.ext_iff, hab]
    · exact fun _ _ h ↦ by simp [Fin.ext h]
  have hlg2 : layerGrid R γ (xNew 0) (Fin.init y_top) lam (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1)
      (Fin.init col_top) =
      layerGrid R γ (Fin.init zM) (Fin.init y_top) lam (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1)
        (Fin.init col_top) := by
    refine layerGrid_congr hkNew rfl ?_ ?_ rfl ?_ ?_ ?_ ?_
    · exact fun a b hab ↦ (congrArg (xNew 0) (Fin.ext (by simp [hab]))).trans (hxNew b)
    · exact fun _ _ h ↦ by simp [Fin.ext h]
    · exact fun _ _ _ ↦ rfl
    · exact fun _ _ _ ↦ rfl
    · exact fun _ _ _ ↦ rfl
    · exact fun _ _ h ↦ by simp [Fin.ext h]
  rw [hlg1, layerGrid_hook_freeze hIce hc zM (Fin.init y_top) lam (fun _ ↦ 0) (Fin.init col_top),
    ite_eq_left hc0.symm, one_mul, multiLayerPsiColor_zero, hlg2]
  simp only [show (Fin.last 1 : Fin 2) = 1 from rfl, Fin.init_def, c, Λ]; ring

/-- Initial-condition reduction for `multiLayerPsiColor` with `m = m' + 1` layers and
`k (Fin.last (m' + 1)) = 1`, eliminating the top layer and restricting to `m'` lower layers. -/
theorem multiLayerPsiColor_initCond {m' : ℕ}
    {R : K → K → (Fin (m' + 3) → K) →
      Matrix (Fin (m' + 3) × Fin (m' + 3)) (Fin (m' + 3) × Fin (m' + 3)) K} {γ : K}
    (hIce : IsIceVertex R) (k : Fin (m' + 2) → ℕ) (hk : k (Fin.last (m' + 1)) = 1)
    (L_I L_II : Fin (m' + 1) → ℕ) (L' : ℕ) (x : (p : Fin (m' + 2)) → Fin (k p) → K)
    (y_I : (q : Fin (m' + 1)) → Fin (L_I q) → K) (y_II : (q : Fin (m' + 1)) → Fin (L_II q) → K)
    (y_top : Fin (L' + 1) → K) (col_I : (q : Fin (m' + 1)) → Fin (L_I q) → Fin (m' + 3))
    (col_II : (q : Fin (m' + 1)) → Fin (L_II q) → Fin (m' + 3))
    (col_top : Fin (L' + 1) → Fin (m' + 3)) (lam : Fin (m' + 3) → K)
    (htop_init : ∀ j : Fin L', col_top j.castSucc = Fin.last (m' + 2))
    (htop_last : col_top (Fin.last L') ≠ Fin.last (m' + 2))
    (hcol_I : ∀ q j, col_I q j ≠ Fin.last (m' + 2))
    (hcol_II : ∀ q j, col_II q j ≠ Fin.last (m' + 2)) :
    let a0 : Fin (k (Fin.last (m' + 1))) := Fin.cast hk.symm 0
    let M1 := Fin.last (m' + 2)
    let c := col_top (Fin.last L')
    let lamNext : Fin (m' + 2) → K :=
      Fin.init (lam + ∑ j : Fin (L_I (Fin.last m')), Pi.single (col_I (Fin.last m') j) γ)
    multiLayerPsiColor R γ k L_I L_II (L' + 1) x y_I y_II y_top col_I col_II col_top lam =
      (∏ j : Fin L',
          R (x (Fin.last (m' + 1)) a0) (y_top j.castSucc)
            (lam - j.1 • Pi.single M1 γ) (c, M1) (c, M1)) *
        R (x (Fin.last (m' + 1)) a0) (y_top (Fin.last L'))
          (lam - L' • Pi.single M1 γ) (M1, c) (c, M1) *
        multiLayerPsiColor (restrictR (lam M1) R) γ (initK k) (initL_I L_I) (initL_II L_II)
          (initL_top L_I L_II)
          (fun q a ↦ x q.castSucc (Fin.cast (initK_apply k q) a))
          (fun q j ↦ y_I q.castSucc (Fin.cast (initL_I_apply L_I q) j))
          (fun q j ↦ y_II q.castSucc (Fin.cast (initL_II_apply L_II q) j))
          (mergedVarFin (y_I (Fin.last m')) (fun _ : Fin 1 ↦ x (Fin.last (m' + 1)) a0)
            (y_II (Fin.last m')) ∘ Fin.cast (initL_top_def L_I L_II))
          (fun q j ↦ restrictColor (hcol_I q.castSucc (Fin.cast (initL_I_apply L_I q) j)))
          (fun q j ↦ restrictColor (hcol_II q.castSucc (Fin.cast (initL_II_apply L_II q) j)))
          (mergedVarFin (fun j ↦ restrictColor (hcol_I (Fin.last m') j))
            (fun _ : Fin 1 ↦ restrictColor htop_last)
            (fun j ↦ restrictColor (hcol_II (Fin.last m') j)) ∘
              Fin.cast (initL_top_def L_I L_II))
          lamNext := by
  dsimp only
  let a0 : Fin (k (Fin.last (m' + 1))) := Fin.cast hk.symm 0
  let M1 := Fin.last (m' + 2); let c := col_top (Fin.last L')
  have hsub : ∀ i : Fin (k (Fin.last (m' + 1))), i = a0 := fun i ↦ by
    have := i.2; exact Fin.ext (by simp only [a0, Fin.val_cast, Fin.val_zero]; omega)
  have hlg : ∀ bend : Fin (k (Fin.last (m' + 1))) → Fin (m' + 3),
      layerGrid R γ (x (Fin.last (m' + 1))) y_top lam bend (fun _ ↦ M1) (fun _ ↦ M1) col_top =
        (if bend a0 = c then 1 else 0) *
          (∏ j : Fin L', R (x (Fin.last (m' + 1)) a0) (y_top j.castSucc)
            (lam - j.1 • Pi.single M1 γ) (c, M1) (c, M1)) *
          R (x (Fin.last (m' + 1)) a0) (y_top (Fin.last L'))
            (lam - L' • Pi.single M1 γ) (M1, c) (c, M1) := fun bend ↦ by
    have hlg0 : layerGrid R γ (x (Fin.last (m' + 1))) y_top lam bend (fun _ ↦ M1) (fun _ ↦ M1)
        col_top = layerGrid R γ (fun _ : Fin 1 ↦ x (Fin.last (m' + 1)) a0) y_top lam
          (fun _ : Fin 1 ↦ bend a0) (fun _ ↦ M1) (fun _ ↦ M1) col_top := by
      refine layerGrid_congr hk rfl ?_ ?_ rfl ?_ ?_ ?_ ?_
      · exact fun i _ _ ↦ congrArg (x (Fin.last (m' + 1))) (hsub i)
      · exact fun _ _ h ↦ by simp [Fin.ext h]
      · exact fun i _ _ ↦ congrArg bend (hsub i)
      · exact fun _ _ _ ↦ rfl
      · exact fun _ _ _ ↦ rfl
      · exact fun _ _ h ↦ by simp [Fin.ext h]
    rw [hlg0, layerGrid_eq_layerGridRow hIce, layerGridRow_succ]
    simp_rw [layerGridRow_zero]
    rw [Finset.sum_eq_single (fun _ ↦ M1)
      (fun vMid _ hv ↦ by rw [ite_eq_right (fun h ↦ hv h.symm), mul_zero])
      (fun h ↦ absurd (Finset.mem_univ _) h), ite_eq_left rfl, mul_one]
    exact singleRow_freeze_initCond hIce htop_last (x (Fin.last (m' + 1)) a0) y_top lam
      (bend a0) col_top htop_init rfl
  rw [multiLayerPsiColor_def]
  conv_lhs => arg 2; ext bend; rw [hlg bend]
  rw [Finset.sum_eq_single (fun _ ↦ c)
    (fun bend _ hne ↦ by
      have hba : bend a0 ≠ c := fun h ↦ hne (funext fun i ↦ by rw [hsub i, h])
      rw [ite_eq_right hba, zero_mul, zero_mul, mul_zero])
    (fun h ↦ absurd (Finset.mem_univ _) h), ite_eq_left rfl, one_mul,
    lowerLayersWeight_succ_eq_multiLayerPsiColor hIce k L_I L_II (fun q ↦ x q.castSucc)
      (x (Fin.last (m' + 1))) y_I y_II col_I col_II lam (fun _ ↦ c) hcol_I hcol_II
      (fun _ ↦ htop_last), mul_comm]
  refine congrArg₂ (· * ·) rfl ?_
  refine multiLayerPsiColor_congr (funext (initK_apply k)).symm (funext (initL_I_apply L_I)).symm
    (funext (initL_II_apply L_II)).symm (by rw [initL_top_def, hk]) ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl
  · exact fun p a b hab ↦ congrArg (x p.castSucc) (Fin.ext (by simpa using hab))
  · exact fun q i j hij ↦ congrArg (y_I q.castSucc) (Fin.ext (by simpa using hij))
  · exact fun q i j hij ↦ congrArg (y_II q.castSucc) (Fin.ext (by simpa using hij))
  · exact fun i j hij ↦ (mergedVarFin_initCond_apply hk (initL_top_def L_I L_II) _ _ _ _ _ _
      (fun _ ↦ rfl) rfl (fun _ ↦ rfl) i).trans (congrArg _ (Fin.ext (by simpa using hij)))
  · exact fun q i j hij ↦ Fin.castSucc_injective _ (by
      simp only [castSucc_restrictColor]
      exact congrArg (col_I q.castSucc) (Fin.ext (by simpa using hij)))
  · exact fun q i j hij ↦ Fin.castSucc_injective _ (by
      simp only [castSucc_restrictColor]
      exact congrArg (col_II q.castSucc) (Fin.ext (by simpa using hij)))
  · exact fun i j hij ↦ (mergedVarFin_initCond_apply hk (initL_top_def L_I L_II) _ _ _ _ _ _
      (fun _ ↦ rfl) rfl (fun _ ↦ rfl) i).trans (congrArg _ (Fin.ext (by simpa using hij)))

/-- Initial-condition evaluation for `multiLayerPsiColor` with `m = 0` (`1` layer) and
`k 0 = 1`. -/
theorem multiLayerPsiColor_zero_initCond
    {R : K → K → (Fin 2 → K) → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K} {γ : K}
    (hIce : IsIceVertex R) (k : Fin 1 → ℕ) (hk : k 0 = 1) (L_I L_II : Fin 0 → ℕ) (L' : ℕ)
    (x : (p : Fin 1) → Fin (k p) → K)
    (y_I : (q : Fin 0) → Fin (L_I q) → K) (y_II : (q : Fin 0) → Fin (L_II q) → K)
    (y_top : Fin (L' + 1) → K) (col_I : (q : Fin 0) → Fin (L_I q) → Fin 2)
    (col_II : (q : Fin 0) → Fin (L_II q) → Fin 2) (col_top : Fin (L' + 1) → Fin 2)
    (lam : Fin 2 → K) (htop_init : ∀ j : Fin L', col_top j.castSucc = 1)
    (htop_last : col_top (Fin.last L') ≠ 1) :
    let a0 : Fin (k 0) := Fin.cast hk.symm 0
    multiLayerPsiColor R γ k L_I L_II (L' + 1) x y_I y_II y_top col_I col_II col_top lam =
      (∏ j : Fin L', R (x 0 a0) (y_top j.castSucc) (lam - j.1 • Pi.single 1 γ) (0, 1) (0, 1)) *
        R (x 0 a0) (y_top (Fin.last L')) (lam - L' • Pi.single 1 γ) (1, 0) (0, 1) := by
  dsimp only
  let a0 : Fin (k 0) := Fin.cast hk.symm 0
  have hc0 : col_top (Fin.last L') = 0 := Fin.ext (by
    have h2 := (col_top (Fin.last L')).2
    have hne : (col_top (Fin.last L')).1 ≠ 1 := fun hv ↦ htop_last (Fin.ext hv)
    omega)
  have hsub : ∀ i : Fin (k 0), i = a0 := fun i ↦ by
    have := i.2; exact Fin.ext (by simp only [a0, Fin.val_cast, Fin.val_zero]; omega)
  have hlg0 : layerGrid R γ (x 0) y_top lam (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) col_top =
      layerGrid R γ (fun _ : Fin 1 ↦ x 0 a0) y_top lam (fun _ : Fin 1 ↦ 0)
        (fun _ ↦ 1) (fun _ ↦ 1) col_top := by
    refine layerGrid_congr hk rfl ?_ ?_ rfl ?_ ?_ ?_ ?_
    · exact fun i _ _ ↦ congrArg (x 0) (hsub i)
    · exact fun _ _ h ↦ by simp [Fin.ext h]
    · exact fun _ _ _ ↦ rfl
    · exact fun _ _ _ ↦ rfl
    · exact fun _ _ _ ↦ rfl
    · exact fun _ _ h ↦ by simp [Fin.ext h]
  rw [multiLayerPsiColor_zero, hlg0, layerGrid_eq_layerGridRow hIce, layerGridRow_succ]
  simp_rw [layerGridRow_zero]
  rw [Finset.sum_eq_single (fun _ ↦ 1)
    (fun vMid _ hv ↦ by rw [ite_eq_right (fun h ↦ hv h.symm), mul_zero])
    (fun h ↦ absurd (Finset.mem_univ _) h), ite_eq_left rfl, mul_one,
    singleRow_freeze_initCond hIce htop_last (x 0 a0) y_top lam 0 col_top htop_init rfl, hc0]
  simp [a0]

/-- Empty-top-layer reduction for `multiLayerPsiColor` with `m = m' + 1` layers, `L_top = 0`,
and `k (Fin.last (m' + 1)) = 0`. -/
theorem multiLayerPsiColor_topZero {m' : ℕ}
    {R : K → K → (Fin (m' + 3) → K) →
      Matrix (Fin (m' + 3) × Fin (m' + 3)) (Fin (m' + 3) × Fin (m' + 3)) K} {γ : K}
    (hIce : IsIceVertex R) (k : Fin (m' + 2) → ℕ) (hk : k (Fin.last (m' + 1)) = 0)
    (L_I L_II : Fin (m' + 1) → ℕ) (x : (p : Fin (m' + 2)) → Fin (k p) → K)
    (y_I : (q : Fin (m' + 1)) → Fin (L_I q) → K) (y_II : (q : Fin (m' + 1)) → Fin (L_II q) → K)
    (y_top : Fin 0 → K) (col_I : (q : Fin (m' + 1)) → Fin (L_I q) → Fin (m' + 3))
    (col_II : (q : Fin (m' + 1)) → Fin (L_II q) → Fin (m' + 3)) (col_top : Fin 0 → Fin (m' + 3))
    (lam : Fin (m' + 3) → K) (hcol_I : ∀ q j, col_I q j ≠ Fin.last (m' + 2))
    (hcol_II : ∀ q j, col_II q j ≠ Fin.last (m' + 2)) :
    let lamNext : Fin (m' + 2) → K :=
      Fin.init (lam + ∑ j : Fin (L_I (Fin.last m')), Pi.single (col_I (Fin.last m') j) γ)
    multiLayerPsiColor R γ k L_I L_II 0 x y_I y_II y_top col_I col_II col_top lam =
      multiLayerPsiColor (restrictR (lam (Fin.last (m' + 2))) R) γ (initK k) (initL_I L_I)
        (initL_II L_II) (topZeroL_top L_I L_II)
        (fun q a ↦ x q.castSucc (Fin.cast (initK_apply k q) a))
        (fun q j ↦ y_I q.castSucc (Fin.cast (initL_I_apply L_I q) j))
        (fun q j ↦ y_II q.castSucc (Fin.cast (initL_II_apply L_II q) j))
        (mergedVarFin (y_I (Fin.last m')) Fin.elim0 (y_II (Fin.last m')) ∘
          Fin.cast (topZeroL_top_def L_I L_II))
        (fun q j ↦ restrictColor (hcol_I q.castSucc (Fin.cast (initL_I_apply L_I q) j)))
        (fun q j ↦ restrictColor (hcol_II q.castSucc (Fin.cast (initL_II_apply L_II q) j)))
        (mergedVarFin (fun j ↦ restrictColor (hcol_I (Fin.last m') j)) Fin.elim0
          (fun j ↦ restrictColor (hcol_II (Fin.last m') j)) ∘
            Fin.cast (topZeroL_top_def L_I L_II))
        lamNext := by
  dsimp only
  let bend0 : Fin (k (Fin.last (m' + 1))) → Fin (m' + 3) := fun a ↦ Fin.elim0 (Fin.cast hk a)
  have hbend : ∀ a, bend0 a ≠ Fin.last (m' + 2) := fun a ↦ Fin.elim0 (Fin.cast hk a)
  have huniq : ∀ b : Fin (k (Fin.last (m' + 1))) → Fin (m' + 3), b = bend0 := fun b ↦
    funext fun a ↦ Fin.elim0 (Fin.cast hk a)
  rw [multiLayerPsiColor_def]
  conv_lhs => arg 2; ext b; rw [layerGrid_zero]
  rw [Finset.sum_eq_single bend0 (fun b _ hb ↦ absurd (huniq b) hb)
    (fun h ↦ absurd (Finset.mem_univ _) h), ite_eq_left (huniq _).symm, mul_one,
    lowerLayersWeight_succ_eq_multiLayerPsiColor hIce k L_I L_II (fun q ↦ x q.castSucc)
      (x (Fin.last (m' + 1))) y_I y_II col_I col_II lam bend0 hcol_I hcol_II hbend]
  refine multiLayerPsiColor_congr (funext (initK_apply k)).symm (funext (initL_I_apply L_I)).symm
    (funext (initL_II_apply L_II)).symm (by rw [topZeroL_top_def, hk]; omega)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl
  · exact fun p a b hab ↦ congrArg (x p.castSucc) (Fin.ext (by simpa using hab))
  · exact fun q i j hij ↦ congrArg (y_I q.castSucc) (Fin.ext (by simpa using hij))
  · exact fun q i j hij ↦ congrArg (y_II q.castSucc) (Fin.ext (by simpa using hij))
  · exact fun i j hij ↦ (mergedVarFin_topZero_apply hk (topZeroL_top_def L_I L_II) _ _ _ _ _
      (fun _ ↦ rfl) (fun _ ↦ rfl) i).trans (congrArg _ (Fin.ext (by simpa using hij)))
  · exact fun q i j hij ↦ Fin.castSucc_injective _ (by
      simp only [castSucc_restrictColor]
      exact congrArg (col_I q.castSucc) (Fin.ext (by simpa using hij)))
  · exact fun q i j hij ↦ Fin.castSucc_injective _ (by
      simp only [castSucc_restrictColor]
      exact congrArg (col_II q.castSucc) (Fin.ext (by simpa using hij)))
  · exact fun i j hij ↦ (mergedVarFin_topZero_apply hk (topZeroL_top_def L_I L_II) _ _ _ _ _
      (fun _ ↦ rfl) (fun _ ↦ rfl) i).trans (congrArg _ (Fin.ext (by simpa using hij)))

/-- Empty-top-layer evaluation for `multiLayerPsiColor` with `m = 0` (`1` layer), `L_top = 0`,
and `k 0 = 0`. -/
theorem multiLayerPsiColor_zero_topZero
    {R : K → K → (Fin 2 → K) → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K} {γ : K}
    (k : Fin 1 → ℕ) (hk : k 0 = 0) (L_I L_II : Fin 0 → ℕ) (x : (p : Fin 1) → Fin (k p) → K)
    (y_I : (q : Fin 0) → Fin (L_I q) → K) (y_II : (q : Fin 0) → Fin (L_II q) → K)
    (y_top : Fin 0 → K) (col_I : (q : Fin 0) → Fin (L_I q) → Fin 2)
    (col_II : (q : Fin 0) → Fin (L_II q) → Fin 2) (col_top : Fin 0 → Fin 2) (lam : Fin 2 → K) :
    multiLayerPsiColor R γ k L_I L_II 0 x y_I y_II y_top col_I col_II col_top lam = 1 := by
  rw [multiLayerPsiColor_zero, layerGrid_zero]
  exact ite_eq_left (funext fun a ↦ Fin.elim0 (Fin.cast hk a))

end ColorRecursions

section FodaManabeRecursions

variable {K : Type*} [CommRing K]

/-- Case B rightmost-column freezing for `multiLayerPsi`, valid for all `m : ℕ`. -/
theorem multiLayerPsi_caseB {m : ℕ}
    {R : K → K → (Fin (m + 2) → K) →
      Matrix (Fin (m + 2) × Fin (m + 2)) (Fin (m + 2) × Fin (m + 2)) K} {γ : K}
    (hIce : IsIceVertex R) (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ) (L' : ℕ)
    (x : (p : Fin (m + 1)) → Fin (k p) → K) (y_I : (q : Fin m) → Fin (L_I q) → K)
    (y_II : (q : Fin m) → Fin (L_II q) → K) (y_top : Fin (L' + 1) → K)
    (I : Fin (m + 1) → Finset ℕ) (lam : Fin (m + 2) → K)
    (hI : IsFodaManabeLabel k L_I L_II (L' + 1) I)
    (hnot : topRightCoord L_I (L' + 1) ∉ I (Fin.last m)) :
    let M1 := Fin.last (m + 1)
    let Λ := lam - ∑ j : Fin L',
      Pi.single (colorOfLabel L_I L_II (L' + 1) I (topSiteCoord L_I j.castSucc)) γ
    multiLayerPsi R γ k L_I L_II (L' + 1) x y_I y_II y_top I lam =
      (∏ a : Fin (k (Fin.last m)),
          R (x (Fin.last m) a) (y_top (Fin.last L')) (Λ - a.1 • Pi.single M1 γ)
            (M1, M1) (M1, M1)) *
        multiLayerPsi R γ k L_I L_II L' x y_I y_II (Fin.init y_top)
          (caseBLabel L_I (L' + 1) I) lam := by
  dsimp only; have hL : 1 ≤ L' + 1 := Nat.succ_pos L'
  have hc : colorOfLabel L_I L_II (L' + 1) I (topSiteCoord L_I (Fin.last L')) = Fin.last (m + 1) :=
    topSiteCoord_last_eq_topRightCoord L_I L' ▸
      (colorOfLabel_topRightCoord_eq_last_iff hL hI).mpr hnot
  have hcolI : (fun q j ↦ colorOfLabel L_I L_II (L' + 1) I (leftSiteCoord L_I q j)) =
      fun q j ↦ colorOfLabel L_I L_II L' (caseBLabel L_I (L' + 1) I) (leftSiteCoord L_I q j) := by
    funext q j
    have hlt : leftSiteCoord L_I q j < topRightCoord L_I (L' + 1) := by
      have := leftOffset_le_sum L_I q.succ; rw [leftOffset_succ] at this
      rw [leftSiteCoord_def, topRightCoord_def]; omega
    have heq := colorOfLabel_caseBLabel (L_top := L' + 1) hL hI hnot hlt.ne
    rw [shiftAfter_of_le hlt.le, Nat.add_sub_cancel] at heq; exact heq.symm
  have hcolII : (fun q j ↦ colorOfLabel L_I L_II (L' + 1) I
        (rightSiteCoord L_I L_II (L' + 1) q j)) =
      fun q j ↦ colorOfLabel L_I L_II L' (caseBLabel L_I (L' + 1) I)
        (rightSiteCoord L_I L_II L' q j) := by
    funext q j
    have hgt : topRightCoord L_I (L' + 1) < rightSiteCoord L_I L_II (L' + 1) q j := by
      rw [topRightCoord_def, rightSiteCoord_def]; omega
    have heq := colorOfLabel_caseBLabel (L_top := L' + 1) hL hI hnot hgt.ne.symm
    rw [← rightSiteCoord_caseB_eq L_I L_II L' q j, Nat.add_sub_cancel] at heq; exact heq.symm
  have hcolTop : Fin.init (fun j : Fin (L' + 1) ↦
        colorOfLabel L_I L_II (L' + 1) I (topSiteCoord L_I j)) =
      fun j : Fin L' ↦ colorOfLabel L_I L_II L' (caseBLabel L_I (L' + 1) I)
        (topSiteCoord L_I j) := by
    funext j; change colorOfLabel L_I L_II (L' + 1) I (topSiteCoord L_I j.castSucc) = _
    rw [topSiteCoord_castSucc]
    have hlt : topSiteCoord L_I j < topRightCoord L_I (L' + 1) := by
      rw [topSiteCoord_def, leftOffset_last, topRightCoord_def]; omega
    have heq := colorOfLabel_caseBLabel (L_top := L' + 1) hL hI hnot hlt.ne
    rw [shiftAfter_of_le hlt.le, Nat.add_sub_cancel] at heq; exact heq.symm
  rw [multiLayerPsi_def, multiLayerPsiColor_caseB hIce k L_I L_II L' x y_I y_II y_top _ _ _ lam hc,
    multiLayerPsi_def, hcolI, hcolII, hcolTop]

/-- Case A hook-freezing recursion for `multiLayerPsi` with `m = m' + 1` layers. -/
theorem multiLayerPsi_caseA_succ {m' : ℕ}
    {R : K → K → (Fin (m' + 3) → K) →
      Matrix (Fin (m' + 3) × Fin (m' + 3)) (Fin (m' + 3) × Fin (m' + 3)) K} {γ : K}
    (hIce : IsIceVertex R) (k : Fin (m' + 2) → ℕ) (k' : ℕ)
    (hk : k (Fin.last (m' + 1)) = k' + 1) (L_I L_II : Fin (m' + 1) → ℕ) (L' : ℕ)
    (x : (p : Fin (m' + 2)) → Fin (k p) → K) (y_I : (q : Fin (m' + 1)) → Fin (L_I q) → K)
    (y_II : (q : Fin (m' + 1)) → Fin (L_II q) → K) (y_top : Fin (L' + 1) → K)
    (I : Fin (m' + 2) → Finset ℕ) (lam : Fin (m' + 3) → K)
    (hI : IsFodaManabeLabel k L_I L_II (L' + 1) I)
    (hmem : topRightCoord L_I (L' + 1) ∈ I (Fin.last (m' + 1)))
    (hVanish : ∀ Λ', R (x (Fin.last (m' + 1)) (Fin.cast hk.symm (Fin.last k')))
      (y_top (Fin.last L')) Λ' (Fin.last (m' + 2), Fin.last (m' + 2))
      (Fin.last (m' + 2), Fin.last (m' + 2)) = 0)
    (xNew : (p : Fin (m' + 2)) → Fin (caseAK k p) → K)
    (hxNew_last : ∀ (a : Fin (caseAK k (Fin.last (m' + 1))))
      (b : Fin (k (Fin.last (m' + 1)))),
      a.1 = b.1 → xNew (Fin.last (m' + 1)) a = x (Fin.last (m' + 1)) b)
    (hxNew_cast : ∀ (q : Fin (m' + 1)) (a : Fin (caseAK k q.castSucc)) (b : Fin (k q.castSucc)),
      a.1 = b.1 → xNew q.castSucc a = x q.castSucc b)
    (y_IINew : (q : Fin (m' + 1)) → Fin (caseAL_II L_II q) → K)
    (hyII_last : ∀ (idx : Fin (caseAL_II L_II (Fin.last m')))
      (idx' : Fin (L_II (Fin.last m') + 1)), idx.1 = idx'.1 →
      y_IINew (Fin.last m') idx = Fin.cons (α := fun _ ↦ K)
        (x (Fin.last (m' + 1)) (Fin.cast hk.symm (Fin.last k'))) (y_II (Fin.last m')) idx')
    (hyII_cast : ∀ (q : Fin m') (idx : Fin (caseAL_II L_II q.castSucc))
      (idx' : Fin (L_II q.castSucc)), idx.1 = idx'.1 →
      y_IINew q.castSucc idx = y_II q.castSucc idx') :
    let M1 := Fin.last (m' + 2)
    let c := colorOfLabel L_I L_II (L' + 1) I (topSiteCoord L_I (Fin.last L'))
    let Λ := lam - ∑ j : Fin L',
      Pi.single (colorOfLabel L_I L_II (L' + 1) I (topSiteCoord L_I j.castSucc)) γ
    let zM : Fin (k' + 1) → K := x (Fin.last (m' + 1)) ∘ Fin.cast hk.symm
    multiLayerPsi R γ k L_I L_II (L' + 1) x y_I y_II y_top I lam =
      (∏ j : Fin L',
          R (zM (Fin.last k')) (y_top j.castSucc)
            (Λ + ((L' : ℤ) - (k' : ℤ) - (j.1 : ℤ)) • Pi.single M1 γ) (c, M1) (c, M1)) *
        (∏ a : Fin k', R (zM a.castSucc) (y_top (Fin.last L'))
          (Λ - a.1 • Pi.single M1 γ) (M1, c) (M1, c)) *
        R (zM (Fin.last k')) (y_top (Fin.last L')) (Λ - k' • Pi.single M1 γ) (M1, c) (c, M1) *
        multiLayerPsi R γ (caseAK k) L_I (caseAL_II L_II) L' xNew y_I y_IINew (Fin.init y_top)
          (caseALabel L_I (L' + 1) I) lam := by
  dsimp only; have hL : 1 ≤ L' + 1 := Nat.succ_pos L'
  have hc : colorOfLabel L_I L_II (L' + 1) I (topSiteCoord L_I (Fin.last L')) ≠
      Fin.last (m' + 2) := by
    rw [topSiteCoord_last_eq_topRightCoord]
    exact (colorOfLabel_topRightCoord_eq_last_iff hL hI).not.mpr (not_not.mpr hmem)
  have hkNew_last : caseAK k (Fin.last (m' + 1)) = k' := by rw [caseAK_last, hk]; omega
  have hLII_last := caseAL_II_last L_II
  have hLII_cast : ∀ q : Fin m', caseAL_II L_II q.castSucc = L_II q.castSucc := fun q ↦
    caseAL_II_of_ne L_II (Fin.castSucc_lt_last q).ne
  let col_IINew : (q : Fin (m' + 1)) → Fin (caseAL_II L_II q) → Fin (m' + 3) := fun q idx ↦
    colorOfLabel L_I (caseAL_II L_II) L' (caseALabel L_I (L' + 1) I)
      (rightSiteCoord L_I (caseAL_II L_II) L' q idx)
  have hcolII_last : ∀ idx : Fin (L_II (Fin.last m') + 1),
      col_IINew (Fin.last m') (Fin.cast hLII_last.symm idx) =
        Fin.cons (α := fun _ ↦ Fin (m' + 3))
          (colorOfLabel L_I L_II (L' + 1) I (topSiteCoord L_I (Fin.last L')))
          (fun j ↦ colorOfLabel L_I L_II (L' + 1) I (rightSiteCoord L_I L_II (L' + 1)
            (Fin.last m') j)) idx := fun idx ↦ Fin.cases
    (by
      simp only [col_IINew, Fin.cons_zero, rightSiteCoord_caseAL_II_last_zero,
        topSiteCoord_last_eq_topRightCoord]; exact colorOfLabel_caseALabel L_I L_II I hL hmem)
    (fun j ↦ by
      simp only [col_IINew, Fin.cons_succ]
      rw [rightSiteCoord_caseAL_II_last_succ]; exact colorOfLabel_caseALabel L_I L_II I hL hmem) idx
  have hcolII_cast : ∀ (q : Fin m') (idx : Fin (L_II q.castSucc)),
      col_IINew q.castSucc (Fin.cast (hLII_cast q).symm idx) =
        colorOfLabel L_I L_II (L' + 1) I (rightSiteCoord L_I L_II (L' + 1) q.castSucc idx) :=
    fun q idx ↦ by
      dsimp only [col_IINew]; rw [rightSiteCoord_caseAL_II_castSucc]
      exact colorOfLabel_caseALabel L_I L_II I hL hmem
  rw [multiLayerPsi_def, multiLayerPsiColor_caseA_succ hIce k k' hk L_I L_II L' x y_I y_II
    y_top _ _ _ lam hc hVanish (caseAK k) hkNew_last (caseAK_castSucc k) (caseAL_II L_II)
    hLII_last hLII_cast xNew (fun a ↦ hxNew_last _ _ (by simp))
    (fun q a ↦ hxNew_cast q _ _ (by simp)) y_IINew
    (fun idx ↦ hyII_last _ idx (by simp)) (fun q idx ↦ hyII_cast q _ idx (by simp))
    col_IINew hcolII_last hcolII_cast, multiLayerPsi_def]
  have hcolI : (fun q j ↦ colorOfLabel L_I L_II (L' + 1) I (leftSiteCoord L_I q j)) =
      fun q j ↦ colorOfLabel L_I (caseAL_II L_II) L' (caseALabel L_I (L' + 1) I)
        (leftSiteCoord L_I q j) :=
    funext fun q ↦ funext fun j ↦
      (colorOfLabel_caseALabel (L_top := L' + 1) L_I L_II I hL hmem).symm
  have hcolTop : Fin.init (fun j : Fin (L' + 1) ↦
        colorOfLabel L_I L_II (L' + 1) I (topSiteCoord L_I j)) =
      fun j : Fin L' ↦ colorOfLabel L_I (caseAL_II L_II) L' (caseALabel L_I (L' + 1) I)
        (topSiteCoord L_I j) := by
    funext j; change colorOfLabel L_I L_II (L' + 1) I (topSiteCoord L_I j.castSucc) = _
    rw [topSiteCoord_castSucc]
    exact (colorOfLabel_caseALabel (L_top := L' + 1) L_I L_II I hL hmem).symm
  rw [hcolI, hcolTop]

/-- Case A hook-freezing recursion for `multiLayerPsi` with `m = 0` (`1` layer,
$\mathfrak{gl}_2$). -/
theorem multiLayerPsi_caseA_zero
    {R : K → K → (Fin 2 → K) → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K} {γ : K}
    (hIce : IsIceVertex R) (k : Fin 1 → ℕ) (k' : ℕ) (hk : k 0 = k' + 1) (L' : ℕ)
    (x : (p : Fin 1) → Fin (k p) → K) (y_top : Fin (L' + 1) → K) (I : Fin 1 → Finset ℕ)
    (lam : Fin 2 → K)
    (hI : IsFodaManabeLabel k (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (L' + 1) I)
    (hmem : L' + 1 ∈ I 0)
    (hVanish : ∀ Λ', R (x 0 (Fin.cast hk.symm (Fin.last k'))) (y_top (Fin.last L')) Λ'
      (1, 1) (1, 1) = 0)
    (xNew : (p : Fin 1) → Fin ((fun _ : Fin 1 ↦ k 0 - 1) p) → K)
    (hxNew : ∀ (a : Fin (k 0 - 1)) (b : Fin (k 0)), a.1 = b.1 → xNew 0 a = x 0 b) :
    let c := colorOfLabel (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (L' + 1) I
      (topSiteCoord (fun q ↦ Fin.elim0 q) (Fin.last L'))
    let Λ := lam - ∑ j : Fin L',
      Pi.single (colorOfLabel (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (L' + 1) I
        (topSiteCoord (fun q ↦ Fin.elim0 q) j.castSucc)) γ
    let zM : Fin (k' + 1) → K := x 0 ∘ Fin.cast hk.symm
    multiLayerPsi R γ k (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (L' + 1) x
        (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) y_top I lam =
      (∏ j : Fin L', R (zM (Fin.last k')) (y_top j.castSucc)
          (Λ + ((L' : ℤ) - (k' : ℤ) - (j.1 : ℤ)) • Pi.single 1 γ) (c, 1) (c, 1)) *
        (∏ a : Fin k', R (zM a.castSucc) (y_top (Fin.last L'))
          (Λ - a.1 • Pi.single 1 γ) (1, c) (1, c)) *
        R (zM (Fin.last k')) (y_top (Fin.last L')) (Λ - k' • Pi.single 1 γ) (1, c) (c, 1) *
        multiLayerPsi R γ (fun _ ↦ k 0 - 1) (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) L' xNew
          (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (Fin.init y_top)
          (caseALabelZero (L' + 1) I) lam := by
  dsimp only
  have hmem' : topRightCoord (fun q ↦ Fin.elim0 q) (L' + 1) ∈ I (Fin.last 0) := by
    simpa [topRightCoord_def] using hmem
  have hc : colorOfLabel (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (L' + 1) I
      (topSiteCoord (fun q ↦ Fin.elim0 q) (Fin.last L')) ≠ Fin.last 1 := by
    rw [topSiteCoord_last_eq_topRightCoord]
    exact (colorOfLabel_topRightCoord_eq_last_iff (Nat.succ_pos L') hI).not.mpr (not_not.mpr hmem')
  have hkNew : (fun _ : Fin 1 ↦ k 0 - 1) 0 = k' := by simp [hk]
  rw [multiLayerPsi_def, multiLayerPsiColor_caseA_zero hIce k k' hk Fin.elim0 Fin.elim0 L' x
    (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) y_top _ _ _ lam hc hVanish
    (fun _ ↦ k 0 - 1) hkNew xNew (fun a ↦ hxNew _ _ (by simp)), multiLayerPsi_def]
  have hcolI : (fun (q : Fin 0) j ↦ colorOfLabel Fin.elim0 Fin.elim0 (L' + 1) I
        (leftSiteCoord Fin.elim0 q j)) =
      fun q j ↦ colorOfLabel Fin.elim0 Fin.elim0 L' (caseALabelZero (L' + 1) I)
        (leftSiteCoord Fin.elim0 q j) := funext fun q ↦ Fin.elim0 q
  have hcolII : (fun (q : Fin 0) j ↦ colorOfLabel Fin.elim0 Fin.elim0 (L' + 1) I
        (rightSiteCoord Fin.elim0 Fin.elim0 (L' + 1) q j)) =
      fun q j ↦ colorOfLabel Fin.elim0 Fin.elim0 L' (caseALabelZero (L' + 1) I)
        (rightSiteCoord Fin.elim0 Fin.elim0 L' q j) := funext fun q ↦ Fin.elim0 q
  have hcolTop : Fin.init (fun j : Fin (L' + 1) ↦
        colorOfLabel Fin.elim0 Fin.elim0 (L' + 1) I (topSiteCoord Fin.elim0 j)) =
      fun j : Fin L' ↦ colorOfLabel Fin.elim0 Fin.elim0 L' (caseALabelZero (L' + 1) I)
        (topSiteCoord Fin.elim0 j) := by
    funext j
    change colorOfLabel Fin.elim0 Fin.elim0 (L' + 1) I (topSiteCoord Fin.elim0 j.castSucc) = _
    rw [topSiteCoord_castSucc]
    have hj : topSiteCoord Fin.elim0 j ∈ Finset.Icc 1 L' := by
      rw [Finset.mem_Icc, topSiteCoord_def, leftOffset_last, Fin.sum_univ_zero]; omega
    exact (colorOfLabel_caseALabelZero (L_top := L' + 1) hj).symm
  rw [hcolI, hcolII, hcolTop]

/-- Initial-condition reduction for `multiLayerPsi` with `m = m' + 1` layers and
`k (Fin.last (m' + 1)) = 1`. -/
theorem multiLayerPsi_initCond {m' : ℕ}
    {R : K → K → (Fin (m' + 3) → K) →
      Matrix (Fin (m' + 3) × Fin (m' + 3)) (Fin (m' + 3) × Fin (m' + 3)) K} {γ : K}
    (hIce : IsIceVertex R) (k : Fin (m' + 2) → ℕ) (hk : k (Fin.last (m' + 1)) = 1)
    (L_I L_II : Fin (m' + 1) → ℕ) (L' : ℕ) (x : (p : Fin (m' + 2)) → Fin (k p) → K)
    (y_I : (q : Fin (m' + 1)) → Fin (L_I q) → K) (y_II : (q : Fin (m' + 1)) → Fin (L_II q) → K)
    (y_top : Fin (L' + 1) → K) (I : Fin (m' + 2) → Finset ℕ) (lam : Fin (m' + 3) → K)
    (hI : IsFodaManabeLabel k L_I L_II (L' + 1) I)
    (hmem : topRightCoord L_I (L' + 1) ∈ I (Fin.last (m' + 1))) :
    let a0 : Fin (k (Fin.last (m' + 1))) := Fin.cast hk.symm 0
    let M1 := Fin.last (m' + 2)
    let c := colorOfLabel L_I L_II (L' + 1) I (topSiteCoord L_I (Fin.last L'))
    let lamNext : Fin (m' + 2) → K := fun j ↦
      shiftedLambdaOfColor γ L_I (colorOfLabel L_I L_II (L' + 1) I) lam (Fin.last m').castSucc
        j.castSucc
    multiLayerPsi R γ k L_I L_II (L' + 1) x y_I y_II y_top I lam =
      (∏ j : Fin L',
          R (x (Fin.last (m' + 1)) a0) (y_top j.castSucc)
            (lam - j.1 • Pi.single M1 γ) (c, M1) (c, M1)) *
        R (x (Fin.last (m' + 1)) a0) (y_top (Fin.last L'))
          (lam - L' • Pi.single M1 γ) (M1, c) (c, M1) *
        multiLayerPsi (restrictR (lam M1) R) γ (initK k) (initL_I L_I) (initL_II L_II)
          (initL_top L_I L_II)
          (fun q a ↦ x q.castSucc (Fin.cast (initK_apply k q) a))
          (fun q j ↦ y_I q.castSucc (Fin.cast (initL_I_apply L_I q) j))
          (fun q j ↦ y_II q.castSucc (Fin.cast (initL_II_apply L_II q) j))
          (mergedVarFin (y_I (Fin.last m')) (fun _ : Fin 1 ↦ x (Fin.last (m' + 1)) a0)
            (y_II (Fin.last m')) ∘ Fin.cast (initL_top_def L_I L_II))
          (initCondLabel L_I (L' + 1) I) lamNext := by
  dsimp only; have hL : 1 ≤ L' + 1 := Nat.succ_pos L'
  have htop_init : ∀ j : Fin L',
      colorOfLabel L_I L_II (L' + 1) I (topSiteCoord L_I j.castSucc) = Fin.last (m' + 2) :=
    fun j ↦ colorOfLabel_topSiteCoord_eq_last_of_k_one hI hk hmem (by simp)
  have htop_last : colorOfLabel L_I L_II (L' + 1) I (topSiteCoord L_I (Fin.last L')) ≠
      Fin.last (m' + 2) := by
    rw [topSiteCoord_last_eq_topRightCoord]
    exact (colorOfLabel_topRightCoord_eq_last_iff hL hI).not.mpr (not_not.mpr hmem)
  have hcol_I := colorOfLabel_leftSiteCoord_ne_last L_I L_II (L' + 1) I
  have hcol_II := colorOfLabel_rightSiteCoord_ne_last L_I L_II (L' + 1) I
  rw [multiLayerPsi_def, multiLayerPsiColor_initCond hIce k hk L_I L_II L' x y_I y_II y_top _ _ _
    lam htop_init htop_last hcol_I hcol_II, multiLayerPsi_def,
    fin_init_add_left_sum_eq_shiftedLambdaOfColor]
  have hcI : (fun q j ↦ restrictColor (hcol_I q.castSucc (Fin.cast (initL_I_apply L_I q) j))) =
      fun q j ↦ colorOfLabel (initL_I L_I) (initL_II L_II) (initL_top L_I L_II)
        (initCondLabel L_I (L' + 1) I) (leftSiteCoord (initL_I L_I) q j) := by
    funext q j; apply Fin.castSucc_injective; rw [castSucc_restrictColor]
    have hle : leftSiteCoord L_I q.castSucc (Fin.cast (initL_I_apply L_I q) j) ≤
        leftOffset L_I (Fin.last (m' + 1)) := by
      have h1 := leftOffset_mono L_I (Fin.le_last q.castSucc.succ); rw [leftOffset_succ] at h1
      have hj := (Fin.cast (initL_I_apply L_I q) j).2; rw [leftSiteCoord_def]; omega
    have hlt : leftSiteCoord L_I q.castSucc (Fin.cast (initL_I_apply L_I q) j) <
        topRightCoord L_I (L' + 1) := by rw [leftOffset_last] at hle; rw [topRightCoord_def]; omega
    have h0 := colorOfLabel_initCondLabel hL hI hk hmem (Or.inl hle); rw [initShift_of_lt hlt] at h0
    have hl : leftSiteCoord (initL_I L_I) q j =
        leftSiteCoord L_I q.castSucc (Fin.cast (initL_I_apply L_I q) j) := by
      rw [leftSiteCoord_def, leftSiteCoord_def, leftOffset_initL_I, Fin.val_cast]
    rw [hl, h0]
  have hcII : (fun q j ↦ restrictColor (hcol_II q.castSucc (Fin.cast (initL_II_apply L_II q) j))) =
      fun q j ↦ colorOfLabel (initL_I L_I) (initL_II L_II) (initL_top L_I L_II)
        (initCondLabel L_I (L' + 1) I) (rightSiteCoord (initL_I L_I) (initL_II L_II)
          (initL_top L_I L_II) q j) := by
    funext q j; apply Fin.castSucc_injective; rw [castSucc_restrictColor]
    let j0 : Fin (L_II q.castSucc) := Fin.cast (initL_II_apply L_II q) j
    have hj_eq : j = Fin.cast (initL_II_apply L_II q).symm j0 := by ext; simp [j0]
    have hge : topRightCoord L_I (L' + 1) ≤ rightSiteCoord L_I L_II (L' + 1) q.castSucc j0 := by
      rw [topRightCoord_def, rightSiteCoord_def]; omega
    conv_rhs => rw [hj_eq]
    rw [rightSiteCoord_initCond_eq L_I L_II L' q j0,
      colorOfLabel_initCondLabel hL hI hk hmem (Or.inr hge)]
  have hcTop : mergedVarFin (fun j ↦ restrictColor (hcol_I (Fin.last m') j))
        (fun _ : Fin 1 ↦ restrictColor htop_last)
        (fun j ↦ restrictColor (hcol_II (Fin.last m') j)) ∘ Fin.cast (initL_top_def L_I L_II) =
      fun idx ↦ colorOfLabel (initL_I L_I) (initL_II L_II) (initL_top L_I L_II)
        (initCondLabel L_I (L' + 1) I) (topSiteCoord (initL_I L_I) idx) := by
    funext idx; apply Fin.castSucc_injective
    simp only [Function.comp_apply, mergedVarFin_def, Fin.val_cast]; split_ifs with h1 h2
    · rw [castSucc_restrictColor]
      have hle : leftSiteCoord L_I (Fin.last m') ⟨idx.1, h1⟩ ≤
          leftOffset L_I (Fin.last (m' + 1)) := by
        rw [leftSiteCoord_def, leftOffset_last, ← leftOffset_last_succ]; omega
      have hlt : leftSiteCoord L_I (Fin.last m') ⟨idx.1, h1⟩ < topRightCoord L_I (L' + 1) := by
        rw [leftOffset_last] at hle; rw [topRightCoord_def]; omega
      have h0 := colorOfLabel_initCondLabel hL hI hk hmem (Or.inl hle)
      rw [initShift_of_lt hlt] at h0
      have ht : topSiteCoord (initL_I L_I) idx = leftSiteCoord L_I (Fin.last m') ⟨idx.1, h1⟩ := by
        rw [topSiteCoord_def, leftSiteCoord_def, leftOffset_initL_I]
      rw [ht, h0]
    · rw [castSucc_restrictColor]
      have ht : topSiteCoord (initL_I L_I) idx =
          initShift (topRightCoord L_I (L' + 1)) (L' + 1) (topRightCoord L_I (L' + 1)) := by
        rw [initShift_of_ge le_rfl, topSiteCoord_def, leftOffset_initL_I, topRightCoord_def,
          ← leftOffset_last_succ]; omega
      rw [ht, colorOfLabel_initCondLabel hL hI hk hmem (Or.inr le_rfl),
        ← topSiteCoord_last_eq_topRightCoord L_I L']
    · rw [castSucc_restrictColor]
      have hidx_lt : idx.1 < L_I (Fin.last m') + 1 + L_II (Fin.last m') :=
        initL_top_def L_I L_II ▸ idx.2
      let j : Fin (L_II (Fin.last m')) := ⟨idx.1 - (L_I (Fin.last m') + 1), by omega⟩
      have hge : topRightCoord L_I (L' + 1) ≤ rightSiteCoord L_I L_II (L' + 1) (Fin.last m') j := by
        rw [topRightCoord_def, rightSiteCoord_def]; omega
      have ht : topSiteCoord (initL_I L_I) idx =
          initShift (topRightCoord L_I (L' + 1)) (L' + 1)
            (rightSiteCoord L_I L_II (L' + 1) (Fin.last m') j) := by
        rw [initShift_of_ge hge, topSiteCoord_def, rightSiteCoord_def, leftOffset_initL_I,
          sum_gt_last_eq_zero, ← leftOffset_last_succ]; simp only [j]; omega
      rw [ht, colorOfLabel_initCondLabel hL hI hk hmem (Or.inr hge)]
  rw [hcI, hcII, hcTop]

/-- Initial-condition evaluation for `multiLayerPsi` with `m = 0` (`1` layer) and `k 0 = 1`. -/
theorem multiLayerPsi_zero_initCond
    {R : K → K → (Fin 2 → K) → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K} {γ : K}
    (hIce : IsIceVertex R) (k : Fin 1 → ℕ) (hk : k 0 = 1) (L' : ℕ)
    (x : (p : Fin 1) → Fin (k p) → K) (y_top : Fin (L' + 1) → K) (I : Fin 1 → Finset ℕ)
    (lam : Fin 2 → K)
    (hI : IsFodaManabeLabel k (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (L' + 1) I)
    (hmem : L' + 1 ∈ I 0) :
    let a0 : Fin (k 0) := Fin.cast hk.symm 0
    multiLayerPsi R γ k (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (L' + 1) x
        (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) y_top I lam =
      (∏ j : Fin L', R (x 0 a0) (y_top j.castSucc) (lam - j.1 • Pi.single 1 γ) (0, 1) (0, 1)) *
        R (x 0 a0) (y_top (Fin.last L')) (lam - L' • Pi.single 1 γ) (1, 0) (0, 1) := by
  have hmem' : topRightCoord Fin.elim0 (L' + 1) ∈ I (Fin.last 0) := by
    simpa [topRightCoord_def] using hmem
  have htop_init : ∀ j : Fin L',
      colorOfLabel Fin.elim0 Fin.elim0 (L' + 1) I (topSiteCoord Fin.elim0 j.castSucc) = 1 :=
    fun j ↦ colorOfLabel_topSiteCoord_eq_last_of_k_one hI hk hmem' (by simp)
  have htop_last :
      colorOfLabel Fin.elim0 Fin.elim0 (L' + 1) I (topSiteCoord Fin.elim0 (Fin.last L')) ≠ 1 := by
    rw [topSiteCoord_last_eq_topRightCoord]
    exact (colorOfLabel_topRightCoord_eq_last_iff (Nat.succ_pos L') hI).not.mpr (not_not.mpr hmem')
  rw [multiLayerPsi_def]
  exact multiLayerPsiColor_zero_initCond hIce k hk Fin.elim0 Fin.elim0 L' x
    (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) y_top _ _ _ lam htop_init htop_last

/-- Empty-top-layer reduction for `multiLayerPsi` with `m = m' + 1` layers and `L_top = 0`. -/
theorem multiLayerPsi_topZero {m' : ℕ}
    {R : K → K → (Fin (m' + 3) → K) →
      Matrix (Fin (m' + 3) × Fin (m' + 3)) (Fin (m' + 3) × Fin (m' + 3)) K} {γ : K}
    (hIce : IsIceVertex R) (k : Fin (m' + 2) → ℕ) (L_I L_II : Fin (m' + 1) → ℕ)
    (x : (p : Fin (m' + 2)) → Fin (k p) → K) (y_I : (q : Fin (m' + 1)) → Fin (L_I q) → K)
    (y_II : (q : Fin (m' + 1)) → Fin (L_II q) → K) (y_top : Fin 0 → K)
    (I : Fin (m' + 2) → Finset ℕ) (lam : Fin (m' + 3) → K)
    (hI : IsFodaManabeLabel k L_I L_II 0 I) :
    let lamNext : Fin (m' + 2) → K := fun j ↦
      shiftedLambdaOfColor γ L_I (colorOfLabel L_I L_II 0 I) lam (Fin.last m').castSucc
        j.castSucc
    multiLayerPsi R γ k L_I L_II 0 x y_I y_II y_top I lam =
      multiLayerPsi (restrictR (lam (Fin.last (m' + 2))) R) γ (initK k) (initL_I L_I)
        (initL_II L_II) (topZeroL_top L_I L_II)
        (fun q a ↦ x q.castSucc (Fin.cast (initK_apply k q) a))
        (fun q j ↦ y_I q.castSucc (Fin.cast (initL_I_apply L_I q) j))
        (fun q j ↦ y_II q.castSucc (Fin.cast (initL_II_apply L_II q) j))
        (mergedVarFin (y_I (Fin.last m')) Fin.elim0 (y_II (Fin.last m')) ∘
          Fin.cast (topZeroL_top_def L_I L_II))
        (topZeroLabel I) lamNext := by
  dsimp only; have hk : k (Fin.last (m' + 1)) = 0 := (eq_empty_of_L_top_zero hI rfl).2
  have hcol_I := colorOfLabel_leftSiteCoord_ne_last L_I L_II 0 I
  have hcol_II := colorOfLabel_rightSiteCoord_ne_last L_I L_II 0 I
  rw [multiLayerPsi_def, multiLayerPsiColor_topZero hIce k hk L_I L_II x y_I y_II y_top _ _ _ lam
    hcol_I hcol_II, multiLayerPsi_def, fin_init_add_left_sum_eq_shiftedLambdaOfColor]
  have hcI : (fun q j ↦ restrictColor (hcol_I q.castSucc (Fin.cast (initL_I_apply L_I q) j))) =
      fun q j ↦ colorOfLabel (initL_I L_I) (initL_II L_II) (topZeroL_top L_I L_II)
        (topZeroLabel I) (leftSiteCoord (initL_I L_I) q j) := by
    funext q j; apply Fin.castSucc_injective; rw [castSucc_restrictColor]
    have hl : leftSiteCoord (initL_I L_I) q j =
        leftSiteCoord L_I q.castSucc (Fin.cast (initL_I_apply L_I q) j) := by
      rw [leftSiteCoord_def, leftSiteCoord_def, leftOffset_initL_I, Fin.val_cast]
    rw [hl, colorOfLabel_topZeroLabel]
  have hcII : (fun q j ↦ restrictColor (hcol_II q.castSucc (Fin.cast (initL_II_apply L_II q) j))) =
      fun q j ↦ colorOfLabel (initL_I L_I) (initL_II L_II) (topZeroL_top L_I L_II)
        (topZeroLabel I) (rightSiteCoord (initL_I L_I) (initL_II L_II)
          (topZeroL_top L_I L_II) q j) := by
    funext q j; apply Fin.castSucc_injective; rw [castSucc_restrictColor]
    let j0 : Fin (L_II q.castSucc) := Fin.cast (initL_II_apply L_II q) j
    have hj_eq : j = Fin.cast (initL_II_apply L_II q).symm j0 := by ext; simp [j0]
    conv_rhs => rw [hj_eq]
    rw [rightSiteCoord_topZero_eq, colorOfLabel_topZeroLabel]
  have hcTop : mergedVarFin (fun j ↦ restrictColor (hcol_I (Fin.last m') j)) Fin.elim0
        (fun j ↦ restrictColor (hcol_II (Fin.last m') j)) ∘ Fin.cast (topZeroL_top_def L_I L_II) =
      fun idx ↦ colorOfLabel (initL_I L_I) (initL_II L_II) (topZeroL_top L_I L_II)
        (topZeroLabel I) (topSiteCoord (initL_I L_I) idx) := by
    funext idx; apply Fin.castSucc_injective
    simp only [Function.comp_apply, mergedVarFin_def, Fin.val_cast]; split_ifs with h1 h2
    · rw [castSucc_restrictColor]
      have ht : topSiteCoord (initL_I L_I) idx = leftSiteCoord L_I (Fin.last m') ⟨idx.1, h1⟩ := by
        rw [topSiteCoord_def, leftSiteCoord_def, leftOffset_initL_I]
      rw [ht, colorOfLabel_topZeroLabel]
    · exact absurd h2 (by omega)
    · rw [castSucc_restrictColor]
      have hidx_lt : idx.1 < L_I (Fin.last m') + L_II (Fin.last m') :=
        topZeroL_top_def L_I L_II ▸ idx.2
      let j : Fin (L_II (Fin.last m')) := ⟨idx.1 - L_I (Fin.last m'), by omega⟩
      have ht : topSiteCoord (initL_I L_I) idx = rightSiteCoord L_I L_II 0 (Fin.last m') j := by
        rw [topSiteCoord_def, rightSiteCoord_def, leftOffset_initL_I, sum_gt_last_eq_zero,
          ← leftOffset_last_succ]; simp only [j]; omega
      have hj_eq : (⟨idx.1 - (L_I (Fin.last m') + 0), by omega⟩ : Fin (L_II (Fin.last m'))) = j :=
        Fin.ext (by simp [j])
      rw [hj_eq, ht, colorOfLabel_topZeroLabel]
  rw [hcI, hcII, hcTop]

/-- Empty-top-layer evaluation for `multiLayerPsi` with `m = 0` (`1` layer) and `L_top = 0`. -/
theorem multiLayerPsi_zero_topZero
    {R : K → K → (Fin 2 → K) → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K} {γ : K}
    (k : Fin 1 → ℕ) (x : (p : Fin 1) → Fin (k p) → K) (y_top : Fin 0 → K)
    (I : Fin 1 → Finset ℕ) (lam : Fin 2 → K)
    (hI : IsFodaManabeLabel k (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) 0 I) :
    multiLayerPsi R γ k (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) 0 x
      (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) y_top I lam = 1 := by
  have hk : k 0 = 0 := (eq_empty_of_L_top_zero hI rfl).2
  rw [multiLayerPsi_def]
  exact multiLayerPsiColor_zero_topZero k hk Fin.elim0 Fin.elim0 x
    (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) y_top _ _ _ lam

end FodaManabeRecursions
end Papers.arxiv_2412_13561
