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

public import Papers.arxiv_2412_13561.EllipticMultisymmetricDefs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Extended Elliptic Weight Function and Theorem 3.4 (`psiEll = W_ell`)

Formalizes the Case A hook-freezing recursions for `W_ell` and Theorem 3.4 (`psiEll_eq_W_ell`)
of Gerrard--Motegi--Sakai (`arXiv:2412.13561v1`) on top of `EllipticMultisymmetricDefs` under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_13561.W_ell_caseA_succ`, `Papers.arxiv_2412_13561.W_ell_caseA_zero`:
  Case A hook-freezing recursions for `W_ell`.
* `Papers.arxiv_2412_13561.psiEll_eq_W_ell`: main elliptic identity `psiEll = W_ell`
  (Theorem 3.4).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2412_13561

section PrivateHelpers

private def finCastEquiv {a b : ℕ} (h : a = b) : Fin a ≃ Fin b :=
  ⟨Fin.cast h, Fin.cast h.symm, fun _ ↦ rfl, fun _ ↦ rfl⟩

private theorem permCongr_symm_cancel {α β : Type*} (e : α ≃ β) (π : Equiv.Perm α) :
    Equiv.permCongr e.symm (Equiv.permCongr e π) = π := by ext x; simp [Equiv.permCongr_apply]

private theorem permCongr_cancel_symm {α β : Type*} (e : α ≃ β) (π : Equiv.Perm β) :
    Equiv.permCongr e (Equiv.permCongr e.symm π) = π := by ext x; simp [Equiv.permCongr_apply]

private theorem permRestrictLast_permExtendLast {k' : ℕ} (τ : Equiv.Perm (Fin k'))
    (h : permExtendLast τ (Fin.last k') = Fin.last k') :
    permRestrictLast (permExtendLast τ) h = τ := by
  ext j; exact congrArg Fin.val (Fin.castSucc_injective k'
    ((permRestrictLast_castSucc _ h j).trans (permExtendLast_castSucc τ j)))

private theorem permExtendLast_injective {k' : ℕ} :
    Function.Injective (permExtendLast (k' := k')) := fun _ _ h ↦ by
  ext j; have hcs := congrArg (fun τ ↦ τ j.castSucc) h
  simp only [permExtendLast_castSucc, Fin.castSucc_inj] at hcs; exact congrArg Fin.val hcs

private theorem dep_fin_eq {m : ℕ} {L : Fin m → ℕ} {α : Type*}
    (f : (p : Fin m) → Fin (L p) → α) {p₁ p₂ : Fin m} (hp : p₁ = p₂)
    {a : Fin (L p₁)} {b : Fin (L p₂)} (hab : a.1 = b.1) : f p₁ a = f p₂ b := by
  subst hp; exact congrArg (f p₁) (Fin.ext hab)

private theorem topSiteCoord_last_eq_topRight_ms {m : ℕ} (L_I : Fin m → ℕ) (L' : ℕ) :
    topSiteCoord L_I (Fin.last L') = topRightCoord L_I (L' + 1) := by
  rw [topSiteCoord_def, leftOffset_last, topRightCoord_def, Fin.val_last]; omega

private noncomputable def ellLower (τ γ : ℂ) {m : ℕ} (k : Fin (m + 1) → ℕ)
    (L_I L_II : Fin m → ℕ) (L_top : ℕ) (z : (p : Fin (m + 1)) → Fin (k p) → ℂ)
    (w_I : (q : Fin m) → Fin (L_I q) → ℂ) (w_II : (q : Fin m) → Fin (L_II q) → ℂ)
    (I : Fin (m + 1) → Finset ℕ) (lam : Fin (m + 2) → ℂ)
    (σ : (p : Fin (m + 1)) → Equiv.Perm (Fin (k p))) (r : Fin m) : ℂ :=
  let col := colorOfLabel L_I L_II L_top I
  ellLayerWeight τ γ (z r.castSucc ∘ σ r.castSucc)
    (mergedVarFin (w_I r) (z r.succ ∘ σ r.succ) (w_II r)) (elemTildeI L_I L_II L_top I r)
    (shiftedLambdaOfColor γ L_I col lam r.castSucc) r.succ.castSucc
    (fun a ↦ col (elemI I r.castSucc a))
    (fun a ↦ colorCount L_I L_II L_top col r.castSucc (elemI I r.castSucc a)
      (col (elemI I r.castSucc a)))
    (fun a ↦ colorCount L_I L_II L_top col r.castSucc (elemI I r.castSucc a) r.succ.castSucc)

private noncomputable def ellTop (τ γ : ℂ) {m : ℕ} (k : Fin (m + 1) → ℕ)
    (L_I L_II : Fin m → ℕ) (L_top : ℕ) (z : (p : Fin (m + 1)) → Fin (k p) → ℂ)
    (w_top : Fin L_top → ℂ) (I : Fin (m + 1) → Finset ℕ) (lam : Fin (m + 2) → ℂ)
    (σ : (p : Fin (m + 1)) → Equiv.Perm (Fin (k p))) : ℂ :=
  let col := colorOfLabel L_I L_II L_top I
  ellLayerWeight τ γ (z (Fin.last m) ∘ σ (Fin.last m)) w_top
    (fun a ↦ elemI I (Fin.last m) a - leftOffset L_I (Fin.last m)) lam (Fin.last (m + 1))
    (fun a ↦ col (elemI I (Fin.last m) a))
    (fun a ↦ colorCount L_I L_II L_top col (Fin.last m) (elemI I (Fin.last m) a)
      (col (elemI I (Fin.last m) a)))
    (fun a ↦ colorCount L_I L_II L_top col (Fin.last m) (elemI I (Fin.last m) a)
      (Fin.last (m + 1)))

private theorem W_ell_eq_layers (τ γ : ℂ) {m : ℕ} (k : Fin (m + 1) → ℕ)
    (L_I L_II : Fin m → ℕ) (L_top : ℕ) (z : (p : Fin (m + 1)) → Fin (k p) → ℂ)
    (w_I : (q : Fin m) → Fin (L_I q) → ℂ) (w_II : (q : Fin m) → Fin (L_II q) → ℂ)
    (w_top : Fin L_top → ℂ) (I : Fin (m + 1) → Finset ℕ) (lam : Fin (m + 2) → ℂ) :
    W_ell τ γ k L_I L_II L_top z w_I w_II w_top I lam =
      ellipticTheta τ γ ^ (∑ p : Fin (m + 1), k p) *
        ∑ σ : (p : Fin (m + 1)) → Equiv.Perm (Fin (k p)),
          (∏ r : Fin m, ellLower τ γ k L_I L_II L_top z w_I w_II I lam σ r) *
            ellTop τ γ k L_I L_II L_top z w_top I lam σ :=
  W_ell_def τ γ k L_I L_II L_top z w_I w_II w_top I lam

private theorem prod_filter_fin_succ_lt {K : Type*} [CommMonoid K] {L' p : ℕ}
    (hp : p ≤ L' + 1) (f : Fin (L' + 1) → K) :
    (∏ i ∈ Finset.univ.filter (fun i : Fin (L' + 1) ↦ i.1 + 1 < p), f i) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin L' ↦ j.1 + 1 < p), f j.castSucc := by
  have him : (Finset.univ.filter fun i : Fin (L' + 1) ↦ i.1 + 1 < p) =
      (Finset.univ.filter fun j : Fin L' ↦ j.1 + 1 < p).image Fin.castSucc := by
    ext i; refine Fin.lastCases ?_ (fun j ↦ by simp [Fin.castSucc_inj]) i
    simp only [Finset.mem_filter, Finset.mem_univ, Fin.val_last, true_and, Finset.mem_image]
    exact ⟨fun h ↦ by omega, fun ⟨j, _, hj⟩ ↦ absurd hj (Fin.castSucc_lt_last j).ne⟩
  rw [him, Finset.prod_image (fun _ _ _ _ h ↦ Fin.castSucc_injective L' h)]

private theorem prod_filter_fin_succ_top {K : Type*} [CommMonoid K] {L' : ℕ}
    (f : Fin (L' + 1) → K) :
    (∏ i ∈ Finset.univ.filter (fun i : Fin (L' + 1) ↦ i.1 + 1 < L' + 1), f i) =
      ∏ j : Fin L', f j.castSucc := by
  rw [prod_filter_fin_succ_lt le_rfl]; congr 1; ext j; simp

private theorem prod_filter_fin_succ_gt_top {K : Type*} [CommMonoid K] {L' : ℕ}
    (f : Fin (L' + 1) → K) :
    (∏ i ∈ Finset.univ.filter (fun i : Fin (L' + 1) ↦ L' + 1 < i.1 + 1), f i) = 1 := by
  rw [Finset.filter_eq_empty_iff.mpr (fun i _ ↦ by have := i.2; omega), Finset.prod_empty]

private theorem prod_filter_fin_succ_gt {K : Type*} [CommMonoid K] {L' p : ℕ}
    (hp : p ≤ L') (f : Fin (L' + 1) → K) :
    (∏ i ∈ Finset.univ.filter (fun i : Fin (L' + 1) ↦ p < i.1 + 1), f i) =
      f (Fin.last L') *
        ∏ j ∈ Finset.univ.filter (fun j : Fin L' ↦ p < j.1 + 1), f j.castSucc := by
  have him : (Finset.univ.filter fun i : Fin (L' + 1) ↦ p < i.1 + 1) =
      insert (Fin.last L')
        ((Finset.univ.filter fun j : Fin L' ↦ p < j.1 + 1).image Fin.castSucc) := by
    ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [Finset.mem_filter, Finset.mem_univ, Fin.val_last, true_and, Finset.mem_insert,
        true_or, iff_true]; omega
    · simp only [Finset.mem_filter, Finset.mem_univ, Fin.val_castSucc, true_and, Finset.mem_insert,
        Finset.mem_image, Fin.castSucc_inj, exists_eq_right]
      exact ⟨Or.inr, fun h ↦ h.elim (fun h' ↦ absurd h' (Fin.castSucc_lt_last j).ne) id⟩
  have hni : Fin.last L' ∉
      (Finset.univ.filter fun j : Fin L' ↦ p < j.1 + 1).image Fin.castSucc := by
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
    exact fun j _ h ↦ (Fin.castSucc_lt_last j).ne h
  rw [him, Finset.prod_insert hni, Finset.prod_image (fun _ _ _ _ h ↦ Fin.castSucc_injective L' h)]

end PrivateHelpers

/-! ### 5. Case A hook-freezing recursion and Theorem 3.4 (`psiEll = W_ell`) -/

section WEllCaseA

private theorem ellLayerWeight_top_caseA_zero (τ γ : ℂ) {N k' L' : ℕ}
    (zM : Fin (k' + 1) → ℂ) (w_top : Fin (L' + 1) → ℂ) (pos : Fin (k' + 1) → ℕ)
    (hpos_lt : ∀ a : Fin k', pos a.castSucc ≤ L')
    (hw : w_top (Fin.last L') = zM (Fin.last k') - γ)
    (lamP : Fin N → ℂ) (rowCol : Fin N) (col_a : Fin (k' + 1) → Fin N)
    (Cc Cnext : Fin (k' + 1) → ℕ) (σ_M : Equiv.Perm (Fin (k' + 1)))
    (hne : σ_M (Fin.last k') ≠ Fin.last k') :
    ellLayerWeight τ γ (zM ∘ σ_M) w_top pos lamP rowCol col_a Cc Cnext = 0 := by
  obtain ⟨a, ha⟩ := σ_M.surjective (Fin.last k')
  have hne_a : a ≠ Fin.last k' := fun h ↦ hne (h ▸ ha)
  obtain ⟨a', rfl⟩ := Fin.eq_castSucc_of_ne_last hne_a
  rw [ellLayerWeight_def]
  refine mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ a'.castSucc) ?_) _
  refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_filter.mpr
    ⟨Finset.mem_univ (Fin.last L'), by simp only [Fin.val_last]; have := hpos_lt a'; omega⟩) ?_)
  simp [ha, hw]

private theorem ellLayerWeight_caseA_zero_of_ne (τ γ : ℂ) {N k_last k' L' : ℕ}
    (hk : k_last = k' + 1) (z_last : Fin k_last → ℂ) (w_top : Fin (L' + 1) → ℂ)
    (pos_raw : Fin k_last → ℕ)
    (hpos_lt : ∀ a : Fin k', pos_raw (Fin.cast hk.symm a.castSucc) ≤ L')
    (hw : w_top (Fin.last L') = z_last (Fin.cast hk.symm (Fin.last k')) - γ)
    (lamP : Fin N → ℂ) (rowCol : Fin N) (col_a : Fin k_last → Fin N)
    (Cc Cnext : Fin k_last → ℕ) (σ_last : Equiv.Perm (Fin k_last))
    (hne : σ_last (Fin.cast hk.symm (Fin.last k')) ≠ Fin.cast hk.symm (Fin.last k')) :
    ellLayerWeight τ γ (z_last ∘ σ_last) w_top pos_raw lamP rowCol col_a Cc Cnext = 0 := by
  let eK : Fin (k' + 1) ≃ Fin k_last := finCastEquiv hk.symm
  have hne' : (Equiv.permCongr eK.symm) σ_last (Fin.last k') ≠ Fin.last k' := fun h ↦
    hne (by simpa [eK, finCastEquiv, Equiv.permCongr_apply] using congrArg eK h)
  rw [ellLayerWeight_congr τ γ hk rfl (z2 := (z_last ∘ eK) ∘ (Equiv.permCongr eK.symm) σ_last)
    (fun a b hab ↦ by obtain rfl : a = eK b := Fin.ext hab; simp [Equiv.permCongr_apply])
    (fun _ _ h ↦ congrArg w_top (Fin.ext h))
    (fun a b hab ↦ by obtain rfl : a = eK b := Fin.ext hab; rfl) lamP rowCol
    (fun a b hab ↦ by obtain rfl : a = eK b := Fin.ext hab; rfl)
    (fun a b hab ↦ by obtain rfl : a = eK b := Fin.ext hab; rfl)
    (fun a b hab ↦ by obtain rfl : a = eK b := Fin.ext hab; rfl)]
  exact ellLayerWeight_top_caseA_zero τ γ (z_last ∘ eK) w_top (pos_raw ∘ eK) hpos_lt hw
    lamP rowCol (col_a ∘ eK) (Cc ∘ eK) (Cnext ∘ eK) _ hne'

private theorem ellLayerWeight_top_caseA_succ {τ γ : ℂ} (hτ : 0 < τ.im) {N k' L' : ℕ}
    (zM : Fin (k' + 1) → ℂ)
    (hz : ∀ a b : Fin (k' + 1), a ≠ b → zM a - zM b ∉ EllipticGamma.periodLattice τ)
    (w_top : Fin (L' + 1) → ℂ) (pos : Fin (k' + 1) → ℕ)
    (hpos_last : pos (Fin.last k') = L' + 1)
    (hpos_lt : ∀ a : Fin k', 1 ≤ pos a.castSucc ∧ pos a.castSucc ≤ L')
    (hw : w_top (Fin.last L') = zM (Fin.last k') - γ)
    (lamP : Fin N → ℂ) (rowCol : Fin N) (col_a : Fin (k' + 1) → Fin N)
    (Cc Cnext : Fin (k' + 1) → ℕ)
    (σ_M : Equiv.Perm (Fin (k' + 1))) (hσ : σ_M (Fin.last k') = Fin.last k') :
    let σ'_M : Equiv.Perm (Fin k') := permRestrictLast σ_M hσ
    let c := col_a (Fin.last k')
    ellLayerWeight τ γ (zM ∘ σ_M) w_top pos lamP rowCol col_a Cc Cnext =
      (∏ j : Fin L', ellipticTheta τ (zM (Fin.last k') - w_top j.castSucc)) *
        (∏ a : Fin k', ellipticTheta τ (zM a.castSucc - zM (Fin.last k') + γ)) *
        (ellipticTheta τ (γ + lamP rowCol - lamP c +
            γ * ((Cc (Fin.last k') : ℤ) - (Cnext (Fin.last k') : ℤ) - 1)) /
          ellipticTheta τ (lamP c - lamP rowCol + γ * (1 - (Cc (Fin.last k') : ℤ)))) *
        ellLayerWeight τ γ (zM ∘ Fin.castSucc ∘ σ'_M) (Fin.init w_top) (pos ∘ Fin.castSucc)
          lamP rowCol (col_a ∘ Fin.castSucc) (Cc ∘ Fin.castSucc) (Cnext ∘ Fin.castSucc) := by
  dsimp only
  let σ'_M := permRestrictLast σ_M hσ; let zInit := zM ∘ Fin.castSucc ∘ σ'_M
  have hσ_cast : ∀ a : Fin k', σ_M a.castSucc = (σ'_M a).castSucc := fun a ↦
    (permRestrictLast_castSucc σ_M hσ a).symm
  have honeTop : oneIdxVal w_top (L' + 1) = w_top (Fin.last L') := by
    rw [oneIdxVal_of_mem _ ⟨Nat.succ_pos L', le_rfl⟩]; rfl
  rw [ellLayerWeight_def, ellLayerWeight_def]
  conv_lhs => arg 1; rw [Fin.prod_univ_castSucc]
  conv_lhs =>
    arg 1; arg 2; simp only [Function.comp_apply]
    rw [hσ, hpos_last, prod_filter_fin_succ_top, prod_filter_fin_succ_gt_top, mul_one,
      honeTop, hw, show zM (Fin.last k') - (zM (Fin.last k') - γ) + lamP rowCol =
        γ + lamP rowCol by ring]
  let termL : Fin k' → ℂ := fun a ↦
    (∏ i ∈ Finset.univ.filter (fun i : Fin L' ↦ i.1 + 1 < pos a.castSucc),
        ellipticTheta τ (zInit a - Fin.init w_top i)) *
      (ellipticTheta τ (zInit a - oneIdxVal (Fin.init w_top) (pos a.castSucc) + lamP rowCol -
          lamP (col_a a.castSucc) + γ * ((Cc a.castSucc : ℤ) - (Cnext a.castSucc : ℤ) - 1)) /
        ellipticTheta τ (lamP (col_a a.castSucc) - lamP rowCol + γ * (1 - (Cc a.castSucc : ℤ)))) *
      (∏ i ∈ Finset.univ.filter (fun i : Fin L' ↦ pos a.castSucc < i.1 + 1),
        ellipticTheta τ (zInit a - Fin.init w_top i - γ))
  have hmain_fac :
      (∏ a : Fin k',
        (∏ i ∈ Finset.univ.filter (fun i : Fin (L' + 1) ↦ i.1 + 1 < pos a.castSucc),
            ellipticTheta τ ((zM ∘ σ_M) a.castSucc - w_top i)) *
          (ellipticTheta τ ((zM ∘ σ_M) a.castSucc - oneIdxVal w_top (pos a.castSucc) +
              lamP rowCol - lamP (col_a a.castSucc) +
              γ * ((Cc a.castSucc : ℤ) - (Cnext a.castSucc : ℤ) - 1)) /
            ellipticTheta τ (lamP (col_a a.castSucc) - lamP rowCol +
              γ * (1 - (Cc a.castSucc : ℤ)))) *
          (∏ i ∈ Finset.univ.filter (fun i : Fin (L' + 1) ↦ pos a.castSucc < i.1 + 1),
            ellipticTheta τ ((zM ∘ σ_M) a.castSucc - w_top i - γ))) =
      (∏ a : Fin k', ellipticTheta τ (zM a.castSucc - zM (Fin.last k'))) * ∏ a, termL a := by
    rw [← Equiv.prod_comp σ'_M (fun x ↦ ellipticTheta τ (zM x.castSucc - zM (Fin.last k'))),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    obtain ⟨hge, hle⟩ := hpos_lt a
    have hone : oneIdxVal w_top (pos a.castSucc) = oneIdxVal (Fin.init w_top) (pos a.castSucc) := by
      rw [oneIdxVal_of_mem _ ⟨hge, hle.trans (Nat.le_succ L')⟩, oneIdxVal_of_mem _ ⟨hge, hle⟩]; rfl
    simp only [Function.comp_apply, termL, zInit]
    rw [hσ_cast a, prod_filter_fin_succ_lt (hle.trans (Nat.le_succ L')),
      prod_filter_fin_succ_gt hle, hone, hw]
    simp only [Fin.init_def]
    rw [show zM (σ'_M a).castSucc - (zM (Fin.last k') - γ) - γ =
      zM (σ'_M a).castSucc - zM (Fin.last k') by ring]; ring
  let vfac (n : ℕ) (u : Fin n → ℂ) : ℂ := ∏ a : Fin n, ∏ b : Fin n,
    if a < b then ellipticTheta τ (u a - u b + γ) / ellipticTheta τ (u a - u b) else 1
  have hvand : vfac (k' + 1) (zM ∘ σ_M) = (∏ a : Fin k',
      ellipticTheta τ (zM a.castSucc - zM (Fin.last k') + γ) /
        ellipticTheta τ (zM a.castSucc - zM (Fin.last k'))) * vfac k' zInit := by
    dsimp only [vfac]
    rw [Fin.prod_univ_castSucc, Finset.prod_eq_one (fun b _ ↦
      ite_eq_right (not_lt_of_ge (Fin.le_last b))), mul_one]
    have hsplit : ∀ a : Fin k', (∏ b : Fin (k' + 1), if a.castSucc < b then
          ellipticTheta τ ((zM ∘ σ_M) a.castSucc - (zM ∘ σ_M) b + γ) /
            ellipticTheta τ ((zM ∘ σ_M) a.castSucc - (zM ∘ σ_M) b) else 1) =
        (ellipticTheta τ (zM (σ'_M a).castSucc - zM (Fin.last k') + γ) /
            ellipticTheta τ (zM (σ'_M a).castSucc - zM (Fin.last k'))) *
          ∏ b : Fin k', if a < b then
              ellipticTheta τ (zInit a - zInit b + γ) / ellipticTheta τ (zInit a - zInit b)
            else 1 := fun a ↦ by
      rw [Fin.prod_univ_castSucc, ite_eq_left (Fin.castSucc_lt_last a), Function.comp_apply,
        Function.comp_apply, hσ, hσ_cast a, mul_comm]
      congr 1; exact Finset.prod_congr rfl fun b _ ↦ by
        simp [zInit, hσ_cast b, Fin.castSucc_lt_castSucc_iff]
    simp_rw [hsplit, Finset.prod_mul_distrib]; congr 1
    exact Equiv.prod_comp σ'_M (fun x ↦ ellipticTheta τ (zM x.castSucc - zM (Fin.last k') + γ) /
      ellipticTheta τ (zM x.castSucc - zM (Fin.last k')))
  have hcancel :
      (∏ a : Fin k', ellipticTheta τ (zM a.castSucc - zM (Fin.last k'))) *
        (∏ a : Fin k', ellipticTheta τ (zM a.castSucc - zM (Fin.last k') + γ) /
          ellipticTheta τ (zM a.castSucc - zM (Fin.last k'))) =
      ∏ a : Fin k', ellipticTheta τ (zM a.castSucc - zM (Fin.last k') + γ) := by
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun a _ ↦ mul_div_cancel₀ _ ?_
    exact ellipticTheta_ne_zero_of_notMem hτ
      (hz a.castSucc (Fin.last k') (Fin.castSucc_lt_last a).ne)
  have hrearr : ∀ A B C D E F : ℂ,
      (A * B) * (C * D) * (E * F) = (C * (A * E) * D) * (B * F) := fun _ _ _ _ _ _ ↦ by ring
  change (_ * (_ * _)) * vfac (k' + 1) (zM ∘ σ_M) = _
  rw [hmain_fac, hvand, hrearr, hcancel]; rfl

private theorem ellLayerWeight_caseA_succ_main {τ γ : ℂ} (hτ : 0 < τ.im)
    {N k_last k_new k' L' : ℕ} (hk : k_last = k' + 1) (hkNew : k_new = k')
    (z_last : Fin k_last → ℂ)
    (hz : ∀ a b : Fin k_last, a ≠ b → z_last a - z_last b ∉ EllipticGamma.periodLattice τ)
    (zNew_last : Fin k_new → ℂ)
    (hzNew : ∀ (a : Fin k_new) (b : Fin k_last), a.1 = b.1 → zNew_last a = z_last b)
    (w_top : Fin (L' + 1) → ℂ)
    (hw : w_top (Fin.last L') = z_last (Fin.cast hk.symm (Fin.last k')) - γ)
    (pos_raw : Fin k_last → ℕ) (pos_new : Fin k_new → ℕ)
    (hpos_last : pos_raw (Fin.cast hk.symm (Fin.last k')) = L' + 1)
    (hpos_lt : ∀ a : Fin k', 1 ≤ pos_raw (Fin.cast hk.symm a.castSucc) ∧
      pos_raw (Fin.cast hk.symm a.castSucc) ≤ L')
    (hpos_eq : ∀ (a : Fin k_new) (b : Fin k_last), a.1 = b.1 → pos_new a = pos_raw b)
    (lamP : Fin N → ℂ) (rowCol : Fin N)
    (col_raw : Fin k_last → Fin N) (col_new : Fin k_new → Fin N)
    (hcol_eq : ∀ (a : Fin k_new) (b : Fin k_last), a.1 = b.1 → col_new a = col_raw b)
    (Cc_raw : Fin k_last → ℕ) (Cc_new : Fin k_new → ℕ)
    (hCc_eq : ∀ (a : Fin k_new) (b : Fin k_last), a.1 = b.1 → Cc_new a = Cc_raw b)
    (Cnext_raw : Fin k_last → ℕ) (Cnext_new : Fin k_new → ℕ)
    (hCnext_eq : ∀ (a : Fin k_new) (b : Fin k_last), a.1 = b.1 → Cnext_new a = Cnext_raw b)
    (τ_last : Equiv.Perm (Fin k_new)) :
    let eK := finCastEquiv hk.symm
    let eNew := finCastEquiv hkNew.symm
    let σ_last := (Equiv.permCongr eK) (permExtendLast ((Equiv.permCongr eNew.symm) τ_last))
    let zM : Fin (k' + 1) → ℂ := z_last ∘ Fin.cast hk.symm
    let c := col_raw (Fin.cast hk.symm (Fin.last k'))
    let C := Cc_raw (Fin.cast hk.symm (Fin.last k'))
    let Cn := Cnext_raw (Fin.cast hk.symm (Fin.last k'))
    ellLayerWeight τ γ (z_last ∘ σ_last) w_top pos_raw lamP rowCol col_raw Cc_raw Cnext_raw =
      (∏ j : Fin L', ellipticTheta τ (zM (Fin.last k') - w_top j.castSucc)) *
        (∏ a : Fin k', ellipticTheta τ (zM a.castSucc - zM (Fin.last k') + γ)) *
        (ellipticTheta τ (γ + lamP rowCol - lamP c + γ * ((C : ℤ) - (Cn : ℤ) - 1)) /
          ellipticTheta τ (lamP c - lamP rowCol + γ * (1 - (C : ℤ)))) *
        ellLayerWeight τ γ (zNew_last ∘ τ_last) (Fin.init w_top) pos_new lamP rowCol
          col_new Cc_new Cnext_new := by
  dsimp only
  let eK := finCastEquiv hk.symm; let eNew := finCastEquiv hkNew.symm
  let τ_M := (Equiv.permCongr eNew.symm) τ_last; let σ_M := permExtendLast τ_M
  let zM : Fin (k' + 1) → ℂ := z_last ∘ Fin.cast hk.symm
  have hσ_fix : σ_M (Fin.last k') = Fin.last k' := permExtendLast_last τ_M
  rw [ellLayerWeight_congr τ γ hk rfl (z2 := zM ∘ σ_M) (y2 := w_top) (p2 := pos_raw ∘ eK)
    (col2 := col_raw ∘ eK) (Cc2 := Cc_raw ∘ eK) (Cn2 := Cnext_raw ∘ eK)
    (fun a b hab ↦ by obtain rfl : a = eK b := Fin.ext hab; rfl)
    (fun _ _ h ↦ congrArg w_top (Fin.ext h))
    (fun a b hab ↦ by obtain rfl : a = eK b := Fin.ext hab; rfl) lamP rowCol
    (fun a b hab ↦ by obtain rfl : a = eK b := Fin.ext hab; rfl)
    (fun a b hab ↦ by obtain rfl : a = eK b := Fin.ext hab; rfl)
    (fun a b hab ↦ by obtain rfl : a = eK b := Fin.ext hab; rfl),
    ellLayerWeight_top_caseA_succ hτ zM
      (fun a b hab ↦ hz _ _ ((Fin.cast_injective hk.symm).ne hab)) w_top (pos_raw ∘ eK)
      hpos_last hpos_lt hw lamP rowCol (col_raw ∘ eK) (Cc_raw ∘ eK) (Cnext_raw ∘ eK)
      σ_M hσ_fix,
    permRestrictLast_permExtendLast τ_M hσ_fix]
  dsimp only [eK, finCastEquiv, Function.comp_apply]; congr 1
  refine ellLayerWeight_congr τ γ hkNew.symm rfl
    (fun a b hab ↦ by
      obtain rfl : b = eNew a := Fin.ext hab.symm
      simp only [Function.comp_apply, τ_M, Equiv.permCongr_apply, zM]; exact (hzNew _ _ rfl).symm)
    (fun _ _ h ↦ congrArg (Fin.init w_top) (Fin.ext h))
    (fun a b hab ↦ by obtain rfl : b = eNew a := Fin.ext hab.symm; exact (hpos_eq _ _ rfl).symm)
    lamP rowCol
    (fun a b hab ↦ by obtain rfl : b = eNew a := Fin.ext hab.symm; exact (hcol_eq _ _ rfl).symm)
    (fun a b hab ↦ by obtain rfl : b = eNew a := Fin.ext hab.symm; exact (hCc_eq _ _ rfl).symm)
    (fun a b hab ↦ by obtain rfl : b = eNew a := Fin.ext hab.symm; exact (hCnext_eq _ _ rfl).symm)

private theorem sum_perm_fix_last {m k' : ℕ} {k kNew : Fin (m + 1) → ℕ}
    (hk : k (Fin.last m) = k' + 1) (hkNew : kNew (Fin.last m) = k')
    (hcast : ∀ q : Fin m, kNew q.castSucc = k q.castSucc)
    (f : ((p : Fin (m + 1)) → Equiv.Perm (Fin (k p))) → ℂ)
    (hf0 : ∀ σ, σ (Fin.last m) (Fin.cast hk.symm (Fin.last k')) ≠
      Fin.cast hk.symm (Fin.last k') → f σ = 0)
    (g : ((p : Fin (m + 1)) → Equiv.Perm (Fin (kNew p))) → ℂ)
    (hfg : ∀ τp, g τp = f (Fin.lastCases
      ((Equiv.permCongr (finCastEquiv hk.symm))
        (permExtendLast ((Equiv.permCongr (finCastEquiv hkNew.symm).symm) (τp (Fin.last m)))))
      (fun q ↦ (Equiv.permCongr (finCastEquiv (hcast q))) (τp q.castSucc)))) :
    (∑ σ, f σ) = ∑ τp, g τp := by
  let eK := finCastEquiv hk.symm; let eNew := finCastEquiv hkNew.symm
  let eCast (q : Fin m) := finCastEquiv (hcast q)
  let S : Finset ((p : Fin (m + 1)) → Equiv.Perm (Fin (k p))) :=
    Finset.univ.filter fun σ ↦ σ (Fin.last m) (eK (Fin.last k')) = eK (Fin.last k')
  rw [← Finset.sum_subset (Finset.subset_univ S) fun σ _ hσ ↦ hf0 σ fun h ↦
    hσ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)]
  symm
  refine Finset.sum_bij (fun τp _ ↦ Fin.lastCases
      ((Equiv.permCongr eK) (permExtendLast ((Equiv.permCongr eNew.symm) (τp (Fin.last m)))))
      (fun q ↦ (Equiv.permCongr (eCast q)) (τp q.castSucc))) ?_ ?_ ?_ (fun τp _ ↦ hfg τp)
  · intro τp _; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    simp [Fin.lastCases_last, Equiv.permCongr_apply]
  · intro τ₁ _ τ₂ _ heq; ext p a; refine Fin.lastCases (fun a ↦ ?_) (fun q a ↦ ?_) p a
    · have htop := congrFun heq (Fin.last m); simp only [Fin.lastCases_last] at htop
      exact congrArg Fin.val (congrArg (fun π : Equiv.Perm _ ↦ π a)
        ((Equiv.permCongr eNew.symm).injective
          (permExtendLast_injective ((Equiv.permCongr eK).injective htop))))
    · have hq := congrFun heq q.castSucc; simp only [Fin.lastCases_castSucc] at hq
      exact congrArg Fin.val (congrArg (fun π : Equiv.Perm _ ↦ π a)
        ((Equiv.permCongr (eCast q)).injective hq))
  · intro σ hσ; rw [Finset.mem_filter] at hσ
    have hfix : (Equiv.permCongr eK.symm) (σ (Fin.last m)) (Fin.last k') = Fin.last k' := by
      simp only [Equiv.permCongr_apply, Equiv.symm_symm]; exact eK.symm_apply_eq.mpr hσ.2
    refine ⟨Fin.lastCases ((Equiv.permCongr eNew)
        (permRestrictLast ((Equiv.permCongr eK.symm) (σ (Fin.last m))) hfix))
      (fun q ↦ (Equiv.permCongr (eCast q).symm) (σ q.castSucc)), Finset.mem_univ _, ?_⟩
    ext p a; refine Fin.lastCases (fun a ↦ ?_) (fun q a ↦ ?_) p a
    · dsimp only; simp only [Fin.lastCases_last]; rw [permCongr_symm_cancel]
      obtain ⟨b, rfl⟩ := eK.surjective a; rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
      refine Fin.lastCases (by rw [permExtendLast_last, hσ.2]) (fun j ↦ ?_) b
      rw [permExtendLast_castSucc, permRestrictLast_castSucc, Equiv.permCongr_apply,
        Equiv.symm_symm, Equiv.apply_symm_apply]
    · dsimp only; simp only [Fin.lastCases_castSucc]; rw [permCongr_cancel_symm]

/-- Case A hook-freezing recursion for `W_ell` with `m = m' + 1` layers. -/
theorem W_ell_caseA_succ {τ γ : ℂ} (hτ : 0 < τ.im) {m' : ℕ} (k : Fin (m' + 2) → ℕ) (k' : ℕ)
    (hk : k (Fin.last (m' + 1)) = k' + 1) (L_I L_II : Fin (m' + 1) → ℕ) (L' : ℕ)
    (z : (p : Fin (m' + 2)) → Fin (k p) → ℂ)
    (hz : ∀ a b, a ≠ b →
      z (Fin.last (m' + 1)) a - z (Fin.last (m' + 1)) b ∉ EllipticGamma.periodLattice τ)
    (w_I : (q : Fin (m' + 1)) → Fin (L_I q) → ℂ)
    (w_II : (q : Fin (m' + 1)) → Fin (L_II q) → ℂ) (w_top : Fin (L' + 1) → ℂ)
    (I : Fin (m' + 2) → Finset ℕ) (lam : Fin (m' + 3) → ℂ)
    (hI : IsFodaManabeLabel k L_I L_II (L' + 1) I)
    (hmem : topRightCoord L_I (L' + 1) ∈ I (Fin.last (m' + 1)))
    (hw : w_top (Fin.last L') = z (Fin.last (m' + 1)) (Fin.cast hk.symm (Fin.last k')) - γ)
    (zNew : (p : Fin (m' + 2)) → Fin (caseAK k p) → ℂ)
    (hzNew_last : ∀ (a : Fin (caseAK k (Fin.last (m' + 1))))
      (b : Fin (k (Fin.last (m' + 1)))),
      a.1 = b.1 → zNew (Fin.last (m' + 1)) a = z (Fin.last (m' + 1)) b)
    (hzNew_cast : ∀ (q : Fin (m' + 1)) (a : Fin (caseAK k q.castSucc)) (b : Fin (k q.castSucc)),
      a.1 = b.1 → zNew q.castSucc a = z q.castSucc b)
    (w_IINew : (q : Fin (m' + 1)) → Fin (caseAL_II L_II q) → ℂ)
    (hwII_last : ∀ (idx : Fin (caseAL_II L_II (Fin.last m')))
      (idx' : Fin (L_II (Fin.last m') + 1)), idx.1 = idx'.1 →
      w_IINew (Fin.last m') idx = Fin.cons (α := fun _ ↦ ℂ)
        (z (Fin.last (m' + 1)) (Fin.cast hk.symm (Fin.last k'))) (w_II (Fin.last m')) idx')
    (hwII_cast : ∀ (q : Fin m') (idx : Fin (caseAL_II L_II q.castSucc))
      (idx' : Fin (L_II q.castSucc)), idx.1 = idx'.1 →
      w_IINew q.castSucc idx = w_II q.castSucc idx') :
    let M1 := Fin.last (m' + 2)
    let c := colorOfLabel L_I L_II (L' + 1) I (topSiteCoord L_I (Fin.last L'))
    let zM : Fin (k' + 1) → ℂ := z (Fin.last (m' + 1)) ∘ Fin.cast hk.symm
    let C := colorCount L_I L_II (L' + 1) (colorOfLabel L_I L_II (L' + 1) I)
      (Fin.last (m' + 1)) (topRightCoord L_I (L' + 1)) c
    W_ell τ γ k L_I L_II (L' + 1) z w_I w_II w_top I lam =
      (∏ j : Fin L', ellipticTheta τ (zM (Fin.last k') - w_top j.castSucc)) *
        (∏ a : Fin k', ellipticTheta τ (zM a.castSucc - zM (Fin.last k') + γ)) *
        (ellipticTheta τ γ *
          ellipticTheta τ (lam M1 - lam c +
            γ * (((k (Fin.last (m' + 1)) : ℤ) - ((L' + 1 : ℕ) : ℤ) + (C : ℤ)) : ℂ)) /
          ellipticTheta τ (lam c - lam M1 + γ * ((1 - (C : ℤ)) : ℂ))) *
        W_ell τ γ (caseAK k) L_I (caseAL_II L_II) L' zNew w_I w_IINew (Fin.init w_top)
          (caseALabel L_I (L' + 1) I) lam := by
  dsimp only
  have hL1 : 1 ≤ L' + 1 := Nat.succ_pos L'
  have hsub : L' + 1 - 1 = L' := rfl
  let col := colorOfLabel L_I L_II (L' + 1) I
  let colNew := colorOfLabel L_I (caseAL_II L_II) L' (caseALabel L_I (L' + 1) I)
  have hkNew_last : caseAK k (Fin.last (m' + 1)) = k' := by rw [caseAK_last, hk]; omega
  have hcol_eq : ∀ r, colorOfLabel L_I (caseAL_II L_II) L' (caseALabel L_I (L' + 1) I) r =
      colorOfLabel L_I L_II (L' + 1) I r := fun r ↦ by
    have h := colorOfLabel_caseALabel L_I L_II I hL1 hmem (r := r); rwa [hsub] at h
  have hlam_eq : ∀ p, shiftedLambdaOfColor γ L_I
        (colorOfLabel L_I (caseAL_II L_II) L' (caseALabel L_I (L' + 1) I)) lam p =
      shiftedLambdaOfColor γ L_I (colorOfLabel L_I L_II (L' + 1) I) lam p := fun p ↦ by
    have h := shiftedLambdaOfColor_caseALabel L_I L_II I hL1 hmem γ lam p; rwa [hsub] at h
  have hcc_cast : ∀ (q : Fin (m' + 1)) (r : ℕ) (l : Fin (m' + 3)), colorCount L_I (caseAL_II L_II)
        L' (colorOfLabel L_I (caseAL_II L_II) L' (caseALabel L_I (L' + 1) I)) q.castSucc r l =
      colorCount L_I L_II (L' + 1) (colorOfLabel L_I L_II (L' + 1) I) q.castSucc r l :=
    fun q r l ↦ by
      have h := colorCount_caseALabel_castSucc L_I L_II I hL1 hmem q r l; rwa [hsub] at h
  have hcc_last : ∀ {r}, r < topRightCoord L_I (L' + 1) → ∀ l,
      colorCount L_I (caseAL_II L_II) L'
          (colorOfLabel L_I (caseAL_II L_II) L' (caseALabel L_I (L' + 1) I))
          (Fin.last (m' + 1)) r l =
        colorCount L_I L_II (L' + 1) (colorOfLabel L_I L_II (L' + 1) I) (Fin.last (m' + 1)) r l :=
    fun hr l ↦ by
      have h := colorCount_caseALabel_last_of_lt L_I L_II I hL1 hmem hr l; rwa [hsub] at h
  have hpos_last : elemI I (Fin.last (m' + 1)) (Fin.cast hk.symm (Fin.last k')) -
      leftOffset L_I (Fin.last (m' + 1)) = L' + 1 := by
    change elemI I (Fin.last (m' + 1)) ⟨k', _⟩ - leftOffset L_I (Fin.last (m' + 1)) = L' + 1
    rw [elemI_last_eq_topRightCoord_of_succ hI hmem hk, topRightCoord_def, leftOffset_last]; omega
  have hpos_lt : ∀ a : Fin k', 1 ≤ elemI I (Fin.last (m' + 1)) (Fin.cast hk.symm a.castSucc) -
      leftOffset L_I (Fin.last (m' + 1)) ∧ elemI I (Fin.last (m' + 1))
        (Fin.cast hk.symm a.castSucc) - leftOffset L_I (Fin.last (m' + 1)) ≤ L' := fun a ↦ by
    have hhat := elemI_last_mem_hatI hI (Fin.cast hk.symm a.castSucc)
    have hlt := elemI_last_lt_topRightCoord_of_mem hI hmem (a := Fin.cast hk.symm a.castSucc)
      (Nat.lt_of_lt_of_eq (Nat.succ_lt_succ a.2) hk.symm)
    simp only [topRightCoord_def] at hlt; rw [leftOffset_last] at hhat ⊢; omega
  have hsum_k : (∑ p : Fin (m' + 2), k p) = 1 + ∑ p : Fin (m' + 2), caseAK k p := by
    rw [Fin.sum_univ_castSucc (f := k), Fin.sum_univ_castSucc (f := caseAK k), hk, caseAK_last, hk]
    have hs : (∑ q : Fin (m' + 1), k q.castSucc) = ∑ q : Fin (m' + 1), caseAK k q.castSucc :=
      Finset.sum_congr rfl fun q _ ↦ (caseAK_castSucc k q).symm
    omega
  have hpow : ellipticTheta τ γ ^ (∑ p : Fin (m' + 2), k p) =
      ellipticTheta τ γ * ellipticTheta τ γ ^ (∑ p : Fin (m' + 2), caseAK k p) := by
    rw [hsum_k, pow_add, pow_one]
  rw [W_ell_eq_layers, W_ell_eq_layers, hpow, mul_assoc (ellipticTheta τ γ),
    mul_left_comm (ellipticTheta τ γ)]
  simp_rw [Finset.mul_sum]
  refine sum_perm_fix_last hk hkNew_last (caseAK_castSucc k) _ (fun σ hne ↦ by
    have htop0 : ellTop τ γ k L_I L_II (L' + 1) z w_top I lam σ = 0 :=
      ellLayerWeight_caseA_zero_of_ne τ γ hk _ _ _ (fun a ↦ (hpos_lt a).2) hw _ _ _ _ _ _ hne
    simp only [htop0, mul_zero]) _ (fun τp ↦ ?_)
  let eK := finCastEquiv hk.symm; let eNew := finCastEquiv hkNew_last.symm
  let eCast (r : Fin (m' + 1)) := finCastEquiv (caseAK_castSucc k r)
  let τ_M := (Equiv.permCongr eNew.symm) (τp (Fin.last (m' + 1)))
  let σ_M := permExtendLast τ_M
  let σ : (p : Fin (m' + 2)) → Equiv.Perm (Fin (k p)) := Fin.lastCases
    ((Equiv.permCongr eK) σ_M) (fun r ↦ (Equiv.permCongr (eCast r)) (τp r.castSucc))
  have hlt_last : ∀ {a : Fin (caseAK k (Fin.last (m' + 1)))} {b : Fin (k (Fin.last (m' + 1)))},
      a.1 = b.1 → elemI I (Fin.last (m' + 1)) b < topRightCoord L_I (L' + 1) := fun {a b} hab ↦
    elemI_last_lt_topRightCoord_of_mem hI hmem (a := b) (by
      rw [← hab]; exact Nat.lt_of_lt_of_eq (Nat.succ_lt_succ a.2) (by rw [hkNew_last, hk]))
  have htop := ellLayerWeight_caseA_succ_main hτ hk hkNew_last (z (Fin.last (m' + 1))) hz
    (zNew (Fin.last (m' + 1))) hzNew_last w_top hw
    (fun a ↦ elemI I (Fin.last (m' + 1)) a - leftOffset L_I (Fin.last (m' + 1)))
    (fun a ↦ elemI (caseALabel L_I (L' + 1) I) (Fin.last (m' + 1)) a -
      leftOffset L_I (Fin.last (m' + 1)))
    hpos_last hpos_lt (fun a b hab ↦ by rw [elemI_caseALabel_last L_I L_II I hI hmem hab])
    lam (Fin.last (m' + 2)) (fun a ↦ col (elemI I (Fin.last (m' + 1)) a))
    (fun a ↦ colNew (elemI (caseALabel L_I (L' + 1) I) (Fin.last (m' + 1)) a))
    (fun a b hab ↦ by rw [elemI_caseALabel_last L_I L_II I hI hmem hab]; exact hcol_eq _)
    (fun a ↦ colorCount L_I L_II (L' + 1) col (Fin.last (m' + 1))
      (elemI I (Fin.last (m' + 1)) a) (col (elemI I (Fin.last (m' + 1)) a)))
    (fun a ↦ colorCount L_I (caseAL_II L_II) L' colNew (Fin.last (m' + 1))
      (elemI (caseALabel L_I (L' + 1) I) (Fin.last (m' + 1)) a)
      (colNew (elemI (caseALabel L_I (L' + 1) I) (Fin.last (m' + 1)) a)))
    (fun a b hab ↦ by
      rw [elemI_caseALabel_last L_I L_II I hI hmem hab]; dsimp only [colNew, col]; rw [hcol_eq]
      exact hcc_last (hlt_last hab) _)
    (fun a ↦ colorCount L_I L_II (L' + 1) col (Fin.last (m' + 1))
      (elemI I (Fin.last (m' + 1)) a) (Fin.last (m' + 2)))
    (fun a ↦ colorCount L_I (caseAL_II L_II) L' colNew (Fin.last (m' + 1))
      (elemI (caseALabel L_I (L' + 1) I) (Fin.last (m' + 1)) a) (Fin.last (m' + 2)))
    (fun a b hab ↦ by
      rw [elemI_caseALabel_last L_I L_II I hI hmem hab]; exact hcc_last (hlt_last hab) _)
    (τp (Fin.last (m' + 1)))
  have haLast_eq : elemI I (Fin.last (m' + 1)) (Fin.cast hk.symm (Fin.last k')) =
      topRightCoord L_I (L' + 1) := elemI_last_eq_topRightCoord_of_succ hI hmem hk
  have hc_eq : col (elemI I (Fin.last (m' + 1)) (Fin.cast hk.symm (Fin.last k'))) =
      col (topSiteCoord L_I (Fin.last L')) := by
    dsimp only [col]; rw [haLast_eq, topSiteCoord_last_eq_topRight_ms]
  have hCn_eq : colorCount L_I L_II (L' + 1) col (Fin.last (m' + 1))
      (elemI I (Fin.last (m' + 1)) (Fin.cast hk.symm (Fin.last k'))) (Fin.last (m' + 2)) =
      L' + 1 - k (Fin.last (m' + 1)) := by rw [haLast_eq, colorCount_last_topRightCoord_last hI]
  have hnum_eq : γ + lam (Fin.last (m' + 2)) - lam (col (topSiteCoord L_I (Fin.last L'))) +
        γ * ((colorCount L_I L_II (L' + 1) col (Fin.last (m' + 1))
              (topRightCoord L_I (L' + 1)) (col (topSiteCoord L_I (Fin.last L'))) : ℤ) -
            ((L' + 1 - k (Fin.last (m' + 1)) : ℕ) : ℤ) - 1) =
      lam (Fin.last (m' + 2)) - lam (col (topSiteCoord L_I (Fin.last L'))) +
        γ * (((k (Fin.last (m' + 1)) : ℤ) - ((L' + 1 : ℕ) : ℤ) +
          (colorCount L_I L_II (L' + 1) col (Fin.last (m' + 1)) (topRightCoord L_I (L' + 1))
            (col (topSiteCoord L_I (Fin.last L'))) : ℤ)) : ℂ) := by
    rw [Nat.cast_sub (k_last_le hI)]; push_cast; ring
  have hcast_z : ∀ (q : Fin (m' + 1)) (a : Fin (caseAK k q.castSucc)) (b : Fin (k q.castSucc)),
      a.1 = b.1 → zNew q.castSucc (τp q.castSucc a) = z q.castSucc (σ q.castSucc b) := by
    intro q a b hab; obtain rfl : b = eCast q a := Fin.ext hab.symm
    have hσq : (σ q.castSucc (eCast q a)).1 = (τp q.castSucc a).1 := by
      simp only [σ, Fin.lastCases_castSucc, Equiv.permCongr_apply]
      exact congrArg Fin.val (congrArg (τp q.castSucc) (Equiv.symm_apply_apply (eCast q) a))
    exact hzNew_cast q (τp q.castSucc a) (σ q.castSucc (eCast q a)) hσq.symm
  have hlow : (∏ r : Fin (m' + 1), ellLower τ γ (caseAK k) L_I (caseAL_II L_II) L' zNew w_I
        w_IINew (caseALabel L_I (L' + 1) I) lam τp r) =
      ∏ r : Fin (m' + 1), ellLower τ γ k L_I L_II (L' + 1) z w_I w_II I lam σ r := by
    refine Finset.prod_congr rfl fun r _ ↦ Fin.lastCases ?_ (fun q' ↦ ?_) r
    · dsimp only [ellLower]; rw [hlam_eq]
      have hK_new : caseAK k (Fin.last m').succ = k' := by
        rw [Fin.succ_last, caseAK_last, hk]; omega
      have hK_old : k (Fin.last m').succ = k' + 1 := by rw [Fin.succ_last, hk]
      have hσ_fix : σ_M (Fin.last k') = Fin.last k' := permExtendLast_last τ_M
      let zM : Fin (k' + 1) → ℂ := z (Fin.last (m' + 1)) ∘ eK
      refine ellLayerWeight_congr τ γ (caseAK_castSucc k (Fin.last m'))
        (by rw [hK_new, hK_old, caseAL_II_last]; omega) (hcast_z (Fin.last m'))
        (fun i j hij ↦ ?_)
        (fun a b hab ↦ elemTildeI_caseALabel L_I L_II I hL1 hmem hI (Fin.last m') hab)
        _ (Fin.last m').succ.castSucc
        (fun a b hab ↦ by rw [elemI_caseALabel_castSucc L_I I (Fin.last m') hab]; exact hcol_eq _)
        (fun a b hab ↦ by
          rw [elemI_caseALabel_castSucc L_I I (Fin.last m') hab, hcol_eq]; exact hcc_cast _ _ _)
        (fun a b hab ↦ by
          rw [elemI_caseALabel_castSucc L_I I (Fin.last m') hab]; exact hcc_cast _ _ _)
      let j1 : Fin (L_I (Fin.last m') + k' + (L_II (Fin.last m') + 1)) :=
        ⟨i.1, Nat.lt_of_lt_of_eq i.2 (by rw [hK_new, caseAL_II_last])⟩
      let j2 : Fin (L_I (Fin.last m') + (k' + 1) + L_II (Fin.last m')) :=
        ⟨j.1, Nat.lt_of_lt_of_eq j.2 (by rw [hK_old])⟩
      have h1 := ellMergedVarFin_congr (i := i) (j := j1) rfl rfl hK_new (caseAL_II_last L_II)
        (u' := fun t : Fin k' ↦ zM (permRestrictLast σ_M hσ_fix t).castSucc)
        (fun a b h ↦ congrArg (w_I (Fin.last m')) (Fin.ext h))
        (fun a b hab ↦ by
          let a' := Fin.cast (congrArg (caseAK k) (Fin.succ_last m')) a
          have hza : zNew (Fin.last m').succ (τp (Fin.last m').succ a) =
              zNew (Fin.last (m' + 1)) (τp (Fin.last (m' + 1)) a') :=
            dep_fin_eq (fun p x ↦ zNew p (τp p x)) (Fin.succ_last m') rfl
          have hae : τp (Fin.last (m' + 1)) a' = eNew (τ_M b) := by
            rw [← (Fin.ext hab.symm : eNew b = a')]; simp [τ_M, Equiv.permCongr_apply]
          have hτ : (τ_M b).1 = ((permRestrictLast σ_M hσ_fix b).castSucc).1 := by
            rw [permRestrictLast_permExtendLast τ_M hσ_fix]; rfl
          exact hza.trans (hzNew_last _ (eK (permRestrictLast σ_M hσ_fix b).castSucc)
            (by rw [hae]; exact hτ))) hwII_last
      have h2 : mergedVarFin (w_I (Fin.last m'))
            (fun t : Fin k' ↦ zM (permRestrictLast σ_M hσ_fix t).castSucc)
            (Fin.cons (zM (Fin.last k')) (w_II (Fin.last m'))) j1 =
          mergedVarFin (w_I (Fin.last m')) (zM ∘ σ_M) (w_II (Fin.last m')) j2 := by
        rw [← mergedVar_succ_eq_mergedVarFin, ← mergedVar_succ_eq_mergedVarFin]
        dsimp only [j1, j2]; rw [hij]
        exact (mergedVar_caseA_step2 (w_I (Fin.last m')) zM (w_II (Fin.last m')) σ_M
          hσ_fix (j.1 + 1)).symm
      have h3 := ellMergedVarFin_congr (i := j2) (j := j) rfl rfl hK_old.symm rfl
        (u := zM ∘ σ_M) (u' := fun x ↦ z (Fin.last m').succ (σ (Fin.last m').succ x))
        (fun a b h ↦ congrArg (w_I (Fin.last m')) (Fin.ext h))
        (fun a b hab ↦ by
          rw [show (zM ∘ σ_M) a = z (Fin.last (m' + 1)) (σ (Fin.last (m' + 1)) (eK a)) from by
            simp [zM, σ, Fin.lastCases_last, Equiv.permCongr_apply]]
          exact dep_fin_eq (fun p x ↦ z p (σ p x)) (Fin.succ_last m').symm hab)
        (fun a b h ↦ congrArg (w_II (Fin.last m')) (Fin.ext h))
      exact h1.trans (h2.trans h3)
    · dsimp only [ellLower]; rw [hlam_eq]
      have hK₂ : caseAK k q'.castSucc.succ = k q'.castSucc.succ := by
        rw [Fin.succ_castSucc, caseAK_castSucc]
      exact ellLayerWeight_congr τ γ (caseAK_castSucc k q'.castSucc)
        (by rw [Fin.succ_castSucc, caseAK_castSucc,
          caseAL_II_of_ne L_II (Fin.castSucc_lt_last q').ne]) (hcast_z q'.castSucc)
        (fun _ _ hij ↦ ellMergedVarFin_congr hij rfl hK₂
          (caseAL_II_of_ne L_II (Fin.castSucc_lt_last q').ne)
          (fun a b h ↦ congrArg (w_I q'.castSucc) (Fin.ext h)) (hcast_z q'.succ) (hwII_cast q'))
        (fun a b hab ↦ elemTildeI_caseALabel L_I L_II I hL1 hmem hI q'.castSucc hab)
        _ q'.castSucc.succ.castSucc
        (fun a b hab ↦ by rw [elemI_caseALabel_castSucc L_I I q'.castSucc hab]; exact hcol_eq _)
        (fun a b hab ↦ by
          rw [elemI_caseALabel_castSucc L_I I q'.castSucc hab, hcol_eq]; exact hcc_cast _ _ _)
        (fun a b hab ↦ by
          rw [elemI_caseALabel_castSucc L_I I q'.castSucc hab]; exact hcc_cast _ _ _)
  change _ = _ * (_ * ((∏ r, ellLower τ γ k L_I L_II (L' + 1) z w_I w_II I lam σ r) *
    ellTop τ γ k L_I L_II (L' + 1) z w_top I lam σ))
  dsimp only [ellTop]
  rw [show σ (Fin.last (m' + 1)) = (Equiv.permCongr eK) σ_M from Fin.lastCases_last,
    htop, hc_eq, hCn_eq, haLast_eq, hnum_eq, ← hlow]; ring

/-- Case A hook-freezing recursion for `W_ell` with `m = 0` (`1` layer, $\mathfrak{gl}_2$). -/
theorem W_ell_caseA_zero {τ γ : ℂ} (hτ : 0 < τ.im) (k : Fin 1 → ℕ) (k' : ℕ) (hk : k 0 = k' + 1)
    (L' : ℕ) (z : (p : Fin 1) → Fin (k p) → ℂ)
    (hz : ∀ a b, a ≠ b → z 0 a - z 0 b ∉ EllipticGamma.periodLattice τ)
    (w_top : Fin (L' + 1) → ℂ) (I : Fin 1 → Finset ℕ) (lam : Fin 2 → ℂ)
    (hI : IsFodaManabeLabel k (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (L' + 1) I)
    (hmem : L' + 1 ∈ I 0)
    (hw : w_top (Fin.last L') = z 0 (Fin.cast hk.symm (Fin.last k')) - γ)
    (zNew : (p : Fin 1) → Fin ((fun _ : Fin 1 ↦ k 0 - 1) p) → ℂ)
    (hzNew : ∀ (a : Fin (k 0 - 1)) (b : Fin (k 0)), a.1 = b.1 → zNew 0 a = z 0 b) :
    let zM : Fin (k' + 1) → ℂ := z 0 ∘ Fin.cast hk.symm
    let C := colorCount (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (L' + 1)
      (colorOfLabel (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (L' + 1) I) 0 (L' + 1) 0
    W_ell τ γ k (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (L' + 1) z
        (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) w_top I lam =
      (∏ j : Fin L', ellipticTheta τ (zM (Fin.last k') - w_top j.castSucc)) *
        (∏ a : Fin k', ellipticTheta τ (zM a.castSucc - zM (Fin.last k') + γ)) *
        (ellipticTheta τ γ *
          ellipticTheta τ (lam 1 - lam 0 +
            γ * (((k 0 : ℤ) - ((L' + 1 : ℕ) : ℤ) + (C : ℤ)) : ℂ)) /
          ellipticTheta τ (lam 0 - lam 1 + γ * ((1 - (C : ℤ)) : ℂ))) *
        W_ell τ γ (fun _ ↦ k 0 - 1) (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) L' zNew
          (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (Fin.init w_top)
          (caseALabelZero (L' + 1) I) lam := by
  dsimp only
  let z0 : Fin 0 → ℕ := fun q ↦ Fin.elim0 q
  let col := colorOfLabel z0 z0 (L' + 1) I
  let colNew := colorOfLabel z0 z0 L' (caseALabelZero (L' + 1) I)
  have hsub : L' + 1 - 1 = L' := rfl
  have hkNew : k 0 - 1 = k' := by omega
  have hmem' : topRightCoord z0 (L' + 1) ∈ I (Fin.last 0) := by
    simpa [z0, topRightCoord_def] using hmem
  have hpos_last : elemI I 0 (Fin.cast hk.symm (Fin.last k')) - leftOffset z0 0 = L' + 1 := by
    change elemI I (Fin.last 0) ⟨k', _⟩ - leftOffset z0 0 = L' + 1
    rw [elemI_last_eq_topRightCoord_of_succ hI hmem' hk, topRightCoord_def, leftOffset_zero,
      Fin.sum_univ_zero]; omega
  have hpos_lt : ∀ a : Fin k', 1 ≤ elemI I 0 (Fin.cast hk.symm a.castSucc) - leftOffset z0 0 ∧
      elemI I 0 (Fin.cast hk.symm a.castSucc) - leftOffset z0 0 ≤ L' := fun a ↦ by
    have hhat := elemI_last_mem_hatI hI (Fin.cast hk.symm a.castSucc)
    have hlt := elemI_last_lt_topRightCoord_of_mem hI hmem' (a := Fin.cast hk.symm a.castSucc)
      (Nat.lt_of_lt_of_eq (Nat.succ_lt_succ a.2) hk.symm)
    change elemI I 0 (Fin.cast hk.symm a.castSucc) < _ at hlt
    change leftOffset z0 (Fin.last 0) + 1 ≤ elemI I 0 (Fin.cast hk.symm a.castSucc) ∧ _ at hhat
    simp only [z0, topRightCoord_def, leftOffset_zero, Fin.sum_univ_zero] at hhat hlt ⊢; omega
  have hsum_k : (∑ p : Fin 1, k p) = 1 + ∑ p : Fin 1, (fun _ : Fin 1 ↦ k 0 - 1) p := by
    rw [Fin.sum_univ_one, Fin.sum_univ_one]; omega
  have hpow : ellipticTheta τ γ ^ (∑ p : Fin 1, k p) =
      ellipticTheta τ γ * ellipticTheta τ γ ^ (∑ p : Fin 1, (fun _ : Fin 1 ↦ k 0 - 1) p) := by
    rw [hsum_k, pow_add, pow_one]
  rw [W_ell_eq_layers, W_ell_eq_layers, hpow, mul_assoc (ellipticTheta τ γ),
    mul_left_comm (ellipticTheta τ γ)]
  simp_rw [Finset.mul_sum]
  refine sum_perm_fix_last hk hkNew (fun q ↦ Fin.elim0 q) _ (fun σ hne ↦ by
    have htop0 : ellTop τ γ k (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (L' + 1)
        z w_top I lam σ = 0 := by
      dsimp only [ellTop]; exact ellLayerWeight_caseA_zero_of_ne τ γ hk _ _ _
        (fun a ↦ (hpos_lt a).2) hw _ _ _ _ _ _ hne
    rw [htop0]; ring) _ (fun τp ↦ ?_)
  let eK := finCastEquiv hk.symm; let eNew := finCastEquiv hkNew.symm
  let σ_M := permExtendLast ((Equiv.permCongr eNew.symm) (τp (Fin.last 0)))
  have hmem_Icc : ∀ {a : Fin (k 0 - 1)} {b : Fin (k 0)}, a.1 = b.1 →
      elemI I 0 b ∈ Finset.Icc 1 L' := fun {a b} hab ↦ by
    have hhat := elemI_last_mem_hatI hI b
    have hlt := elemI_last_lt_topRightCoord_of_mem hI hmem' (a := b)
      (by have := a.2; rw [← hab]; change a.1 + 1 < k 0; omega)
    change leftOffset z0 (Fin.last 0) + 1 ≤ elemI I (Fin.last 0) b ∧ _ at hhat
    rw [leftOffset_last, Fin.sum_univ_zero, zero_add] at hhat
    change elemI I (Fin.last 0) b < _ at hlt
    rw [topRightCoord_def, Fin.sum_univ_zero, zero_add] at hlt
    exact Finset.mem_Icc.mpr ⟨hhat.1, by change elemI I (Fin.last 0) b ≤ L'; omega⟩
  have hcol_eq : ∀ {r}, r ∈ Finset.Icc 1 L' → colNew r = col r := fun hr ↦ by
    dsimp only [colNew, col]
    simpa only [hsub] using colorOfLabel_caseALabelZero (L_top := L' + 1) (I := I) (by rwa [hsub])
  have hcc_eq : ∀ {r}, r ≤ L' → ∀ l, colorCount z0 z0 L' colNew 0 r l =
      colorCount z0 z0 (L' + 1) col 0 r l := fun hr l ↦ by
    dsimp only [colNew, col]
    simpa only [hsub] using colorCount_caseALabelZero (L_top := L' + 1) (I := I) hr l
  have htop := ellLayerWeight_caseA_succ_main hτ hk hkNew (z (Fin.last 0)) hz
    (zNew (Fin.last 0)) hzNew w_top hw
    (fun a ↦ elemI I (Fin.last 0) a - leftOffset z0 (Fin.last 0))
    (fun a ↦ elemI (k := fun _ ↦ k 0 - 1) (caseALabelZero (L' + 1) I) (Fin.last 0) a -
      leftOffset z0 (Fin.last 0))
    hpos_last hpos_lt (fun a b hab ↦ by
      change elemI (k := fun _ ↦ k 0 - 1) (caseALabelZero (L' + 1) I) 0 a - leftOffset z0 0 =
        elemI I 0 b - leftOffset z0 0
      rw [elemI_caseALabelZero hI hmem hab])
    lam (Fin.last (0 + 1)) (fun a ↦ col (elemI I (Fin.last 0) a))
    (fun a ↦ colNew (elemI (k := fun _ ↦ k 0 - 1) (caseALabelZero (L' + 1) I) (Fin.last 0) a))
    (fun a b hab ↦ by
      change colNew (elemI (k := fun _ ↦ k 0 - 1) (caseALabelZero (L' + 1) I) 0 a) =
        col (elemI I 0 b)
      rw [elemI_caseALabelZero hI hmem hab]; exact hcol_eq (hmem_Icc hab))
    (fun a ↦ colorCount z0 z0 (L' + 1) col (Fin.last 0) (elemI I (Fin.last 0) a)
      (col (elemI I (Fin.last 0) a)))
    (fun a ↦ colorCount z0 z0 L' colNew (Fin.last 0)
      (elemI (k := fun _ ↦ k 0 - 1) (caseALabelZero (L' + 1) I) (Fin.last 0) a)
      (colNew (elemI (k := fun _ ↦ k 0 - 1) (caseALabelZero (L' + 1) I) (Fin.last 0) a)))
    (fun a b hab ↦ by
      change colorCount z0 z0 L' colNew 0
          (elemI (k := fun _ ↦ k 0 - 1) (caseALabelZero (L' + 1) I) 0 a)
          (colNew (elemI (k := fun _ ↦ k 0 - 1) (caseALabelZero (L' + 1) I) 0 a)) =
        colorCount z0 z0 (L' + 1) col 0 (elemI I 0 b) (col (elemI I 0 b))
      rw [elemI_caseALabelZero hI hmem hab, hcol_eq (hmem_Icc hab)]
      exact hcc_eq (Finset.mem_Icc.mp (hmem_Icc hab)).2 _)
    (fun a ↦ colorCount z0 z0 (L' + 1) col (Fin.last 0) (elemI I (Fin.last 0) a) (Fin.last (0 + 1)))
    (fun a ↦ colorCount z0 z0 L' colNew (Fin.last 0)
      (elemI (k := fun _ ↦ k 0 - 1) (caseALabelZero (L' + 1) I) (Fin.last 0) a) (Fin.last (0 + 1)))
    (fun a b hab ↦ by
      change colorCount z0 z0 L' colNew 0
          (elemI (k := fun _ ↦ k 0 - 1) (caseALabelZero (L' + 1) I) 0 a) (Fin.last (0 + 1)) =
        colorCount z0 z0 (L' + 1) col 0 (elemI I 0 b) (Fin.last (0 + 1))
      rw [elemI_caseALabelZero hI hmem hab]
      exact hcc_eq (Finset.mem_Icc.mp (hmem_Icc hab)).2 _)
    (τp (Fin.last 0))
  have haLast_eq : elemI I (Fin.last 0) (Fin.cast hk.symm (Fin.last k')) = L' + 1 := by
    change elemI I 0 ⟨k', _⟩ = L' + 1
    simpa [z0, topRightCoord_def] using elemI_last_eq_topRightCoord_of_succ hI hmem' hk
  have hc_eq : col (elemI I (Fin.last 0) (Fin.cast hk.symm (Fin.last k'))) = 0 := by
    rw [haLast_eq]
    have hne : col (L' + 1) ≠ Fin.last 1 := by
      simpa [col, z0, topRightCoord_def, leftOffset_zero] using
        (colorOfLabel_topRightCoord_eq_last_iff (Nat.succ_pos L') hI).not.mpr (not_not.mpr hmem')
    have hlt := (col (L' + 1)).2
    have hnv : (col (L' + 1)).1 ≠ 1 := fun hv ↦ hne (Fin.ext hv)
    exact Fin.ext (by simp only [Fin.val_zero]; omega)
  have hCn_eq : colorCount z0 z0 (L' + 1) col (Fin.last 0)
      (elemI I (Fin.last 0) (Fin.cast hk.symm (Fin.last k'))) (Fin.last (0 + 1)) =
      L' + 1 - k 0 := by
    rw [haLast_eq]
    simpa [z0, topRightCoord_def, leftOffset_zero] using colorCount_last_topRightCoord_last hI
  have hnum_eq : γ + lam 1 - lam 0 +
        γ * ((colorCount z0 z0 (L' + 1) col 0 (L' + 1) 0 : ℤ) - ((L' + 1 - k 0 : ℕ) : ℤ) - 1) =
      lam 1 - lam 0 + γ * (((k 0 : ℤ) - ((L' + 1 : ℕ) : ℤ) +
        (colorCount z0 z0 (L' + 1) col 0 (L' + 1) 0 : ℤ)) : ℂ) := by
    rw [Nat.cast_sub (by simpa using k_last_le hI)]; push_cast; ring
  let zM : Fin (k' + 1) → ℂ := z 0 ∘ Fin.cast hk.symm
  let C := colorCount z0 z0 (L' + 1) col 0 (L' + 1) 0
  have htop' : ellTop τ γ k (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (L' + 1) z w_top I lam
        (Fin.lastCases ((Equiv.permCongr eK) σ_M) fun q ↦
          (Equiv.permCongr (finCastEquiv (Fin.elim0 q))) (τp q.castSucc)) =
      (∏ j : Fin L', ellipticTheta τ (zM (Fin.last k') - w_top j.castSucc)) *
        (∏ a : Fin k', ellipticTheta τ (zM a.castSucc - zM (Fin.last k') + γ)) *
        (ellipticTheta τ (lam 1 - lam 0 + γ * (((k 0 : ℤ) - ((L' + 1 : ℕ) : ℤ) + (C : ℤ)) : ℂ)) /
          ellipticTheta τ (lam 0 - lam 1 + γ * ((1 - (C : ℤ)) : ℂ))) *
        ellTop τ γ (fun _ ↦ k 0 - 1) (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) L' zNew
          (Fin.init w_top) (caseALabelZero (L' + 1) I) lam τp := by
    dsimp only [ellTop]; rw [Fin.lastCases_last]; refine htop.trans ?_
    rw [show z (Fin.last 0) ∘ Fin.cast hk.symm = zM from rfl, hc_eq, hCn_eq, haLast_eq,
      show (Fin.last (0 + 1) : Fin 2) = 1 from rfl,
      show colorCount z0 z0 (L' + 1) col (Fin.last 0) (L' + 1) 0 = C from rfl, hnum_eq]
  simp only [Fin.prod_univ_zero, one_mul]
  trans (ellipticTheta τ γ ^ ∑ p, (fun _ : Fin 1 ↦ k 0 - 1) p) * (ellipticTheta τ γ *
      ((∏ j : Fin L', ellipticTheta τ (zM (Fin.last k') - w_top j.castSucc)) *
        (∏ a : Fin k', ellipticTheta τ (zM a.castSucc - zM (Fin.last k') + γ)) *
        (ellipticTheta τ (lam 1 - lam 0 +
            γ * (((k 0 : ℤ) - ((L' + 1 : ℕ) : ℤ) + (C : ℤ)) : ℂ)) /
          ellipticTheta τ (lam 0 - lam 1 + γ * ((1 - (C : ℤ)) : ℂ))) *
        ellTop τ γ (fun _ ↦ k 0 - 1) (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) L' zNew
          (Fin.init w_top) (caseALabelZero (L' + 1) I) lam τp))
  · ring
  · congr 2; exact htop'.symm

/-- **Theorem 3.4**: explicit elliptic multisymmetric weight representation `psiEll = W_ell` for
every Foda--Manabe label tuple `I`, generic dynamical parameter `lam`, and lattice-separated
spectral tuple `z`. -/
theorem psiEll_eq_W_ell {τ γ : ℂ} (hτ : 0 < τ.im) {m : ℕ} (k : Fin (m + 1) → ℕ)
    (L_I L_II : Fin m → ℕ) (L_top : ℕ) (z : (p : Fin (m + 1)) → Fin (k p) → ℂ)
    (w_I : (q : Fin m) → Fin (L_I q) → ℂ) (w_II : (q : Fin m) → Fin (L_II q) → ℂ)
    (w_top : Fin L_top → ℂ) (I : Fin (m + 1) → Finset ℕ) {lam : Fin (m + 2) → ℂ}
    (hI : IsFodaManabeLabel k L_I L_II L_top I) (hlam : IsGenericDynParam τ γ lam)
    (hz : ∀ p a b, a ≠ b → z p a - z p b ∉ EllipticGamma.periodLattice τ) :
    psiEll τ γ k L_I L_II L_top z w_I w_II w_top I lam =
      W_ell τ γ k L_I L_II L_top z w_I w_II w_top I lam :=
  eq_of_korepin_ell τ γ hτ (fun {_} ↦ psiEll τ γ) (fun {_} ↦ W_ell τ γ)
    (fun {_} ↦ psiEll_topZero τ γ) (fun {_} ↦ W_ell_topZero τ γ)
    (psiEll_zero_topZero τ γ) (W_ell_zero_topZero τ γ)
    (fun {_} ↦ psiEll_caseB τ γ) (fun {_} ↦ W_ell_caseB τ γ)
    (fun {_} k hk L_I L_II L' z w_I w_II w_top I _lam hlam' hI hmem ↦
      psiEll_initCond hτ k hk L_I L_II L' z w_I w_II w_top I hlam' hI hmem)
    (fun {_} k hk L_I L_II L' z w_I w_II w_top I lam _ hI hmem ↦
      W_ell_initCond τ γ k hk L_I L_II L' z w_I w_II w_top I lam hI hmem)
    (fun k hk L' z w_top I _lam hlam' hI hmem ↦
      psiEll_zero_initCond hτ k hk L' z w_top I hlam' hI hmem)
    (fun k hk L' z w_top I lam _ hI hmem ↦
      W_ell_zero_initCond τ γ k hk L' z w_top I lam hI hmem)
    (fun {_} k L_I L_II L' z w_I w_II w_top I lam hI hmem _ ↦
      psiEll_mem_thetaSpace hτ k L_I L_II L' z w_I w_II w_top I lam hI hmem)
    (fun {_} k L_I L_II L' z w_I w_II w_top I lam hI hmem _ ↦
      W_ell_mem_thetaSpace hτ k L_I L_II L' z w_I w_II w_top I lam hI hmem)
    (fun {_} k L_I L_II L_top z w_I w_II w_top I _lam hlam' σ ↦
      psiEll_perm_top k L_I L_II L_top z w_I w_II w_top I hlam' σ)
    (fun {_} k L_I L_II L_top z w_I w_II w_top I lam _ σ ↦
      W_ell_perm_top τ γ k L_I L_II L_top z w_I w_II w_top I lam σ)
    (fun {_} k k' hk L_I L_II L' z _ w_I w_II w_top I _lam hlam' hI hmem hw zNew hzNew_last
        hzNew_cast w_IINew hwII_last hwII_cast ↦
      psiEll_caseA_succ hτ k k' hk L_I L_II L' z w_I w_II w_top I hlam' hI hmem hw zNew
        hzNew_last hzNew_cast w_IINew hwII_last hwII_cast)
    (fun {_} k k' hk L_I L_II L' z hzL w_I w_II w_top I lam _ hI hmem hw zNew hzNew_last
        hzNew_cast w_IINew hwII_last hwII_cast ↦
      W_ell_caseA_succ hτ k k' hk L_I L_II L' z hzL w_I w_II w_top I lam hI hmem hw zNew
        hzNew_last hzNew_cast w_IINew hwII_last hwII_cast)
    (fun k k' hk L' z _ w_top I _lam hlam' hI hmem hw zNew hzNew ↦
      psiEll_caseA_zero hτ k k' hk L' z w_top I hlam' hI hmem hw zNew hzNew)
    (fun k k' hk L' z hz0 w_top I lam _ hI hmem hw zNew hzNew ↦
      W_ell_caseA_zero hτ k k' hk L' z hz0 w_top I lam hI hmem hw zNew hzNew)
    k L_I L_II L_top z w_I w_II w_top I hI hlam hz

end WEllCaseA

end Papers.arxiv_2412_13561
