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

public import Papers.arxiv_2412_13561.Elliptic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Extended Elliptic Weight Function: Definition and Korepin Properties

Formalizes Definition 3.3 (`W_ell`, eq. (37), `\eqref{5-extended-wavefunction}`) and its
theta-space, top-layer symmetry, Case B, initial-condition, and empty-top-layer properties
(Section 3.3 of Gerrard--Motegi--Sakai, `arXiv:2412.13561v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_13561.oneIdxVal`, `Papers.arxiv_2412_13561.ellLayerWeight`,
  `Papers.arxiv_2412_13561.W_ell`, `Papers.arxiv_2412_13561.W_ell_def`: extended elliptic
  multisymmetric weight function (Definition 3.3) with corrected squeezed induced bounds
  `elemTildeI` on lower layers.
* `Papers.arxiv_2412_13561.W_ell_mem_thetaSpace`, `Papers.arxiv_2412_13561.W_ell_perm_top`,
  `Papers.arxiv_2412_13561.W_ell_caseB`, `Papers.arxiv_2412_13561.W_ell_initCond`,
  `Papers.arxiv_2412_13561.W_ell_zero_initCond`, `Papers.arxiv_2412_13561.W_ell_topZero`,
  `Papers.arxiv_2412_13561.W_ell_zero_topZero`: Korepin properties of `W_ell` prior to Case A.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2412_13561

/-! ### 1. Layer weight and extended elliptic weight function (Definition 3.3) -/

section Definition

/-- 1-indexed accessor into a `Fin L → K` vector, returning `0` outside `1 .. L`. -/
def oneIdxVal {K : Type*} [Zero K] {L : ℕ} (v : Fin L → K) (i : ℕ) : K :=
  if hi : 1 ≤ i ∧ i ≤ L then v ⟨i - 1, by omega⟩ else 0

theorem oneIdxVal_def {K : Type*} [Zero K] {L : ℕ} (v : Fin L → K) (i : ℕ) :
    oneIdxVal v i = if hi : 1 ≤ i ∧ i ≤ L then v ⟨i - 1, by omega⟩ else 0 := by rfl

theorem oneIdxVal_of_mem {K : Type*} [Zero K] {L : ℕ} (v : Fin L → K) {i : ℕ}
    (hi : 1 ≤ i ∧ i ≤ L) : oneIdxVal v i = v ⟨i - 1, by omega⟩ := by simp [oneIdxVal_def, hi]

theorem oneIdxVal_mergedVarFin {K : Type*} [Zero K] {L₁ K₂ L₂ : ℕ}
    (vI : Fin L₁ → K) (u : Fin K₂ → K) (vII : Fin L₂ → K) (i : ℕ) :
    oneIdxVal (mergedVarFin vI u vII) i = mergedVar vI u vII i := by
  rw [oneIdxVal_def, mergedVar_def]

/-- Single-layer elliptic factor of the extended weight function (Definition 3.3, eq. (37),
`\eqref{5-extended-wavefunction}`), evaluated at permuted auxiliary parameters `z_p`, quantum
parameters `y_p`, 1-indexed split positions `pos`, shifted dynamical parameters `lamP`, row exit
color `rowCol`, site colors `col_a`, and dynamical counting symbols `Cc`, `Cnext`. -/
noncomputable def ellLayerWeight (τ γ : ℂ) {N k_p L_p : ℕ} (z_p : Fin k_p → ℂ)
    (y_p : Fin L_p → ℂ) (pos : Fin k_p → ℕ) (lamP : Fin N → ℂ) (rowCol : Fin N)
    (col_a : Fin k_p → Fin N) (Cc Cnext : Fin k_p → ℕ) : ℂ :=
  (∏ a : Fin k_p,
    (∏ i ∈ Finset.univ.filter (fun i : Fin L_p ↦ i.1 + 1 < pos a),
        ellipticTheta τ (z_p a - y_p i)) *
      (ellipticTheta τ (z_p a - oneIdxVal y_p (pos a) + lamP rowCol - lamP (col_a a) +
          γ * ((Cc a : ℤ) - (Cnext a : ℤ) - 1)) /
        ellipticTheta τ (lamP (col_a a) - lamP rowCol + γ * (1 - (Cc a : ℤ)))) *
      (∏ i ∈ Finset.univ.filter (fun i : Fin L_p ↦ pos a < i.1 + 1),
        ellipticTheta τ (z_p a - y_p i - γ))) *
  (∏ a : Fin k_p, ∏ b : Fin k_p,
    if a < b then ellipticTheta τ (z_p a - z_p b + γ) / ellipticTheta τ (z_p a - z_p b)
    else 1)

theorem ellLayerWeight_def (τ γ : ℂ) {N k_p L_p : ℕ} (z_p : Fin k_p → ℂ)
    (y_p : Fin L_p → ℂ) (pos : Fin k_p → ℕ) (lamP : Fin N → ℂ) (rowCol : Fin N)
    (col_a : Fin k_p → Fin N) (Cc Cnext : Fin k_p → ℕ) :
    ellLayerWeight τ γ z_p y_p pos lamP rowCol col_a Cc Cnext =
      (∏ a : Fin k_p,
        (∏ i ∈ Finset.univ.filter (fun i : Fin L_p ↦ i.1 + 1 < pos a),
            ellipticTheta τ (z_p a - y_p i)) *
          (ellipticTheta τ (z_p a - oneIdxVal y_p (pos a) + lamP rowCol - lamP (col_a a) +
              γ * ((Cc a : ℤ) - (Cnext a : ℤ) - 1)) /
            ellipticTheta τ (lamP (col_a a) - lamP rowCol + γ * (1 - (Cc a : ℤ)))) *
          (∏ i ∈ Finset.univ.filter (fun i : Fin L_p ↦ pos a < i.1 + 1),
            ellipticTheta τ (z_p a - y_p i - γ))) *
      (∏ a : Fin k_p, ∏ b : Fin k_p,
        if a < b then ellipticTheta τ (z_p a - z_p b + γ) / ellipticTheta τ (z_p a - z_p b)
        else 1) := by rfl

/-- Extended elliptic multisymmetric weight function $W$ (Definition 3.3, eq. (37),
`\eqref{5-extended-wavefunction}`).

Formalization note (see `README.md` `## Formalization Notes`): Section 2.2 defines
$\widetilde{\boldsymbol{I}}^{(p)}$ already squeezed into
$\{1, \dots, L_p^{\mathrm{I}} + k_{p+1} + L_p^{\mathrm{II}}\}$ without lower-layer offsets, so
the lower-layer (`r : Fin m`) bounds use `elemTildeI` directly without double-subtracting
`leftOffset L_I r.castSucc`, while the top layer (`Fin.last m`) subtracts
`leftOffset L_I (Fin.last m)`. -/
noncomputable def W_ell (τ γ : ℂ) {m : ℕ} (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ)
    (L_top : ℕ) (z : (p : Fin (m + 1)) → Fin (k p) → ℂ)
    (w_I : (q : Fin m) → Fin (L_I q) → ℂ) (w_II : (q : Fin m) → Fin (L_II q) → ℂ)
    (w_top : Fin L_top → ℂ) (I : Fin (m + 1) → Finset ℕ) (lam : Fin (m + 2) → ℂ) : ℂ :=
  let col := colorOfLabel L_I L_II L_top I
  ellipticTheta τ γ ^ (∑ p : Fin (m + 1), k p) *
    ∑ σ : (p : Fin (m + 1)) → Equiv.Perm (Fin (k p)),
      (∏ r : Fin m,
        let lamP := shiftedLambdaOfColor γ L_I col lam r.castSucc
        ellLayerWeight τ γ (z r.castSucc ∘ σ r.castSucc)
          (mergedVarFin (w_I r) (z r.succ ∘ σ r.succ) (w_II r))
          (elemTildeI L_I L_II L_top I r) lamP r.succ.castSucc
          (fun a ↦ col (elemI I r.castSucc a))
          (fun a ↦ colorCount L_I L_II L_top col r.castSucc (elemI I r.castSucc a)
            (col (elemI I r.castSucc a)))
          (fun a ↦ colorCount L_I L_II L_top col r.castSucc (elemI I r.castSucc a)
            r.succ.castSucc)) *
      ellLayerWeight τ γ (z (Fin.last m) ∘ σ (Fin.last m)) w_top
        (fun a ↦ elemI I (Fin.last m) a - leftOffset L_I (Fin.last m))
        lam (Fin.last (m + 1))
        (fun a ↦ col (elemI I (Fin.last m) a))
        (fun a ↦ colorCount L_I L_II L_top col (Fin.last m) (elemI I (Fin.last m) a)
          (col (elemI I (Fin.last m) a)))
        (fun a ↦ colorCount L_I L_II L_top col (Fin.last m) (elemI I (Fin.last m) a)
          (Fin.last (m + 1)))

theorem W_ell_def (τ γ : ℂ) {m : ℕ} (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ)
    (L_top : ℕ) (z : (p : Fin (m + 1)) → Fin (k p) → ℂ)
    (w_I : (q : Fin m) → Fin (L_I q) → ℂ) (w_II : (q : Fin m) → Fin (L_II q) → ℂ)
    (w_top : Fin L_top → ℂ) (I : Fin (m + 1) → Finset ℕ) (lam : Fin (m + 2) → ℂ) :
    W_ell τ γ k L_I L_II L_top z w_I w_II w_top I lam =
      let col := colorOfLabel L_I L_II L_top I
      ellipticTheta τ γ ^ (∑ p : Fin (m + 1), k p) *
        ∑ σ : (p : Fin (m + 1)) → Equiv.Perm (Fin (k p)),
          (∏ r : Fin m,
            let lamP := shiftedLambdaOfColor γ L_I col lam r.castSucc
            ellLayerWeight τ γ (z r.castSucc ∘ σ r.castSucc)
              (mergedVarFin (w_I r) (z r.succ ∘ σ r.succ) (w_II r))
              (elemTildeI L_I L_II L_top I r) lamP r.succ.castSucc
              (fun a ↦ col (elemI I r.castSucc a))
              (fun a ↦ colorCount L_I L_II L_top col r.castSucc (elemI I r.castSucc a)
                (col (elemI I r.castSucc a)))
              (fun a ↦ colorCount L_I L_II L_top col r.castSucc (elemI I r.castSucc a)
                r.succ.castSucc)) *
          ellLayerWeight τ γ (z (Fin.last m) ∘ σ (Fin.last m)) w_top
            (fun a ↦ elemI I (Fin.last m) a - leftOffset L_I (Fin.last m))
            lam (Fin.last (m + 1))
            (fun a ↦ col (elemI I (Fin.last m) a))
            (fun a ↦ colorCount L_I L_II L_top col (Fin.last m) (elemI I (Fin.last m) a)
              (col (elemI I (Fin.last m) a)))
            (fun a ↦ colorCount L_I L_II L_top col (Fin.last m) (elemI I (Fin.last m) a)
              (Fin.last (m + 1))) := by rfl

end Definition

/-! ### 2. Private layer-weight, index, and permutation helpers -/

section PrivateHelpers

private def finCastEquiv {a b : ℕ} (h : a = b) : Fin a ≃ Fin b :=
  ⟨Fin.cast h, Fin.cast h.symm, fun _ ↦ rfl, fun _ ↦ rfl⟩

private theorem permCongr_symm_cancel {α β : Type*} (e : α ≃ β) (π : Equiv.Perm α) :
    Equiv.permCongr e.symm (Equiv.permCongr e π) = π := by ext x; simp [Equiv.permCongr_apply]

private theorem permCongr_cancel_symm {α β : Type*} (e : α ≃ β) (π : Equiv.Perm β) :
    Equiv.permCongr e (Equiv.permCongr e.symm π) = π := by ext x; simp [Equiv.permCongr_apply]

private theorem permCongr_finCastEquiv_cancel {a b : ℕ} (h1 : a = b) (h2 : b = a)
    (π : Equiv.Perm (Fin a)) :
    Equiv.permCongr (finCastEquiv h2) (Equiv.permCongr (finCastEquiv h1) π) = π := by ext x; rfl

private theorem sum_perm_fin1 {k : Fin 1 → ℕ} (hk : k 0 ≤ 1)
    (f : ((p : Fin 1) → Equiv.Perm (Fin (k p))) → ℂ) : (∑ σ, f σ) = f (fun _ ↦ 1) :=
  Finset.sum_eq_single (fun _ ↦ 1) (fun σ _ hne ↦ by
    exfalso; apply hne; ext p a; obtain rfl : p = 0 := Fin.eq_zero p
    have := a.2; have := (σ 0 a).2; simp; omega) (fun h ↦ absurd (Finset.mem_univ _) h)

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
            ellTop τ γ k L_I L_II L_top z w_top I lam σ := by rfl

private theorem ellLayerWeight_congr_map (τ γ : ℂ) {N1 N2 k1 k2 L1 L2 : ℕ}
    (hk : k1 = k2) (hL : L1 = L2) (f : Fin N1 → Fin N2)
    {z1 : Fin k1 → ℂ} {z2 : Fin k2 → ℂ} (hz : ∀ a b, a.1 = b.1 → z1 a = z2 b)
    {y1 : Fin L1 → ℂ} {y2 : Fin L2 → ℂ} (hy : ∀ i j, i.1 = j.1 → y1 i = y2 j)
    {p1 : Fin k1 → ℕ} {p2 : Fin k2 → ℕ} (hp : ∀ a b, a.1 = b.1 → p1 a = p2 b)
    {lam1 : Fin N1 → ℂ} {lam2 : Fin N2 → ℂ} (hlam : ∀ c : Fin N1, lam1 c = lam2 (f c))
    {rc1 : Fin N1} {rc2 : Fin N2} (hrc : f rc1 = rc2)
    {col1 : Fin k1 → Fin N1} {col2 : Fin k2 → Fin N2}
    (hcol : ∀ a b, a.1 = b.1 → f (col1 a) = col2 b)
    {Cc1 : Fin k1 → ℕ} {Cc2 : Fin k2 → ℕ} (hCc : ∀ a b, a.1 = b.1 → Cc1 a = Cc2 b)
    {Cn1 : Fin k1 → ℕ} {Cn2 : Fin k2 → ℕ} (hCn : ∀ a b, a.1 = b.1 → Cn1 a = Cn2 b) :
    ellLayerWeight τ γ z1 y1 p1 lam1 rc1 col1 Cc1 Cn1 =
      ellLayerWeight τ γ z2 y2 p2 lam2 rc2 col2 Cc2 Cn2 := by
  subst hk hL; obtain rfl : z1 = z2 := funext fun a ↦ hz a a rfl
  obtain rfl : y1 = y2 := funext fun i ↦ hy i i rfl
  obtain rfl : p1 = p2 := funext fun a ↦ hp a a rfl
  obtain rfl : Cc1 = Cc2 := funext fun a ↦ hCc a a rfl
  obtain rfl : Cn1 = Cn2 := funext fun a ↦ hCn a a rfl
  rw [ellLayerWeight_def, ellLayerWeight_def]; congr 1
  refine Finset.prod_congr rfl fun a _ ↦ ?_; rw [hlam rc1, hlam (col1 a), hrc, hcol a a rfl]

theorem ellLayerWeight_congr (τ γ : ℂ) {N k1 k2 L1 L2 : ℕ} (hk : k1 = k2) (hL : L1 = L2)
    {z1 : Fin k1 → ℂ} {z2 : Fin k2 → ℂ} (hz : ∀ a b, a.1 = b.1 → z1 a = z2 b)
    {y1 : Fin L1 → ℂ} {y2 : Fin L2 → ℂ} (hy : ∀ i j, i.1 = j.1 → y1 i = y2 j)
    {p1 : Fin k1 → ℕ} {p2 : Fin k2 → ℕ} (hp : ∀ a b, a.1 = b.1 → p1 a = p2 b)
    (lam : Fin N → ℂ) (rc : Fin N)
    {col1 : Fin k1 → Fin N} {col2 : Fin k2 → Fin N} (hcol : ∀ a b, a.1 = b.1 → col1 a = col2 b)
    {Cc1 : Fin k1 → ℕ} {Cc2 : Fin k2 → ℕ} (hCc : ∀ a b, a.1 = b.1 → Cc1 a = Cc2 b)
    {Cn1 : Fin k1 → ℕ} {Cn2 : Fin k2 → ℕ} (hCn : ∀ a b, a.1 = b.1 → Cn1 a = Cn2 b) :
    ellLayerWeight τ γ z1 y1 p1 lam rc col1 Cc1 Cn1 =
      ellLayerWeight τ γ z2 y2 p2 lam rc col2 Cc2 Cn2 :=
  ellLayerWeight_congr_map τ γ hk hL id hz hy hp (fun _ ↦ rfl) rfl hcol hCc hCn

private theorem ellLayerWeight_zero (τ γ : ℂ) {N k_p L_p : ℕ} (hk : k_p = 0) (z_p : Fin k_p → ℂ)
    (y_p : Fin L_p → ℂ) (pos : Fin k_p → ℕ) (lamP : Fin N → ℂ) (rowCol : Fin N)
    (col_a : Fin k_p → Fin N) (Cc Cnext : Fin k_p → ℕ) :
    ellLayerWeight τ γ z_p y_p pos lamP rowCol col_a Cc Cnext = 1 := by
  subst hk; rw [ellLayerWeight_def]; simp

private theorem ellLayerWeight_one (τ γ : ℂ) {N k_p L_p : ℕ} (hk : k_p = 1) (z_p : Fin k_p → ℂ)
    (y_p : Fin L_p → ℂ) (pos : Fin k_p → ℕ) (lamP : Fin N → ℂ) (rowCol : Fin N)
    (col_a : Fin k_p → Fin N) (Cc Cnext : Fin k_p → ℕ) :
    let a0 : Fin k_p := Fin.cast hk.symm 0
    ellLayerWeight τ γ z_p y_p pos lamP rowCol col_a Cc Cnext =
      (∏ i ∈ Finset.univ.filter (fun i : Fin L_p ↦ i.1 + 1 < pos a0),
          ellipticTheta τ (z_p a0 - y_p i)) *
        (ellipticTheta τ (z_p a0 - oneIdxVal y_p (pos a0) + lamP rowCol - lamP (col_a a0) +
            γ * ((Cc a0 : ℤ) - (Cnext a0 : ℤ) - 1)) /
          ellipticTheta τ (lamP (col_a a0) - lamP rowCol + γ * (1 - (Cc a0 : ℤ)))) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin L_p ↦ pos a0 < i.1 + 1),
          ellipticTheta τ (z_p a0 - y_p i - γ)) := by
  subst hk; rw [ellLayerWeight_def]; simp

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

theorem ellMergedVarFin_congr {K : Type*} {L₁ K₂ L₂ L₁' K₂' L₂' : ℕ}
    {vI : Fin L₁ → K} {u : Fin K₂ → K} {vII : Fin L₂ → K}
    {vI' : Fin L₁' → K} {u' : Fin K₂' → K} {vII' : Fin L₂' → K}
    {i : Fin (L₁ + K₂ + L₂)} {j : Fin (L₁' + K₂' + L₂')} (hij : i.1 = j.1)
    (hL₁ : L₁ = L₁') (hK₂ : K₂ = K₂') (hL₂ : L₂ = L₂')
    (hvI : ∀ a b, a.1 = b.1 → vI a = vI' b) (hu : ∀ a b, a.1 = b.1 → u a = u' b)
    (hvII : ∀ a b, a.1 = b.1 → vII a = vII' b) :
    mergedVarFin vI u vII i = mergedVarFin vI' u' vII' j := by
  subst hL₁ hK₂ hL₂; obtain rfl : i = j := Fin.ext hij
  simp only [mergedVarFin_def]; split_ifs; exacts [hvI _ _ rfl, hu _ _ rfl, hvII _ _ rfl]

private def initPermEquiv {m' : ℕ} (k : Fin (m' + 2) → ℕ) (hk : k (Fin.last (m' + 1)) ≤ 1) :
    ((p : Fin (m' + 1)) → Equiv.Perm (Fin (initK k p))) ≃
      ((p : Fin (m' + 2)) → Equiv.Perm (Fin (k p))) where
  toFun σ' := Fin.lastCases 1 (fun r ↦ Equiv.permCongr (finCastEquiv (initK_apply k r)) (σ' r))
  invFun σ r := Equiv.permCongr (finCastEquiv (initK_apply k r).symm) (σ r.castSucc)
  left_inv σ' := funext fun r ↦ by
    dsimp only; rw [Fin.lastCases_castSucc, permCongr_finCastEquiv_cancel]
  right_inv σ := funext (Fin.lastCases (by
    ext a; have := a.2; have := (σ (Fin.last (m' + 1)) a).2
    simp only [Fin.lastCases_last, Equiv.Perm.coe_one, id_eq]; omega) fun r ↦ by
    dsimp only; rw [Fin.lastCases_castSucc, permCongr_finCastEquiv_cancel])

private theorem initPermEquiv_val_eq {m' : ℕ} (k : Fin (m' + 2) → ℕ)
    (hk : k (Fin.last (m' + 1)) ≤ 1) (σ' : (p : Fin (m' + 1)) → Equiv.Perm (Fin (initK k p)))
    {r : Fin (m' + 1)} {p : Fin (m' + 2)} (hp : p = r.castSucc)
    (a : Fin (initK k r)) (b : Fin (k p)) (hab : a.1 = b.1) :
    (initPermEquiv k hk σ' p b).1 = (σ' r a).1 := by
  subst hp; simp only [initPermEquiv, Equiv.coe_fn_mk, Fin.lastCases_castSucc,
    Equiv.permCongr_apply]; exact congrArg Fin.val (congrArg (σ' r) (Fin.ext hab.symm))

private theorem colorCount_caseBLabel_last_of_lt {m : ℕ} {k : Fin (m + 1) → ℕ}
    {L_I L_II : Fin m → ℕ} {L' : ℕ} {I : Fin (m + 1) → Finset ℕ}
    (hI : IsFodaManabeLabel k L_I L_II (L' + 1) I)
    (hnot : topRightCoord L_I (L' + 1) ∉ I (Fin.last m))
    {r : ℕ} (hr : r < topRightCoord L_I (L' + 1)) :
    colorCount L_I L_II L' (colorOfLabel L_I L_II L' (caseBLabel L_I (L' + 1) I))
        (Fin.last m) r (Fin.last (m + 1)) =
      colorCount L_I L_II (L' + 1) (colorOfLabel L_I L_II (L' + 1) I)
        (Fin.last m) r (Fin.last (m + 1)) := by
  rw [colorCount_def, colorCount_def]; congr 1; ext j
  simp only [Finset.mem_filter, hatI_last, Finset.mem_Icc]
  have htr : topRightCoord L_I (L' + 1) = topRightCoord L_I L' + 1 := by
    simp only [topRightCoord_def]; omega
  have hcol : ∀ hjr : j ≤ r, colorOfLabel L_I L_II L' (caseBLabel L_I (L' + 1) I) j =
      colorOfLabel L_I L_II (L' + 1) I j := fun hjr ↦ by
    have hc := colorOfLabel_caseBLabel (Nat.succ_pos L') hI hnot (lt_of_le_of_lt hjr hr).ne
    rwa [shiftAfter_of_le (lt_of_le_of_lt hjr hr).le, show L' + 1 - 1 = L' from rfl] at hc
  exact ⟨fun ⟨⟨hj1, _⟩, hjr, hc⟩ ↦ ⟨⟨hj1, by omega⟩, hjr, (hcol hjr).symm.trans hc⟩,
    fun ⟨⟨hj1, _⟩, hjr, hc⟩ ↦ ⟨⟨hj1, by omega⟩, hjr, (hcol hjr).trans hc⟩⟩

end PrivateHelpers

/-! ### 3. Theta-space membership, top-layer symmetry, and Case B for `W_ell` -/

section WEllProperties

/-- Theta-space membership $W \in \Theta_{k_M}(\chi)$ as a function of $w^{(M)}_{L_M}$ in Case A. -/
theorem W_ell_mem_thetaSpace {τ γ : ℂ} (hτ : 0 < τ.im) {m : ℕ} (k : Fin (m + 1) → ℕ)
    (L_I L_II : Fin m → ℕ) (L' : ℕ) (z : (p : Fin (m + 1)) → Fin (k p) → ℂ)
    (w_I : (q : Fin m) → Fin (L_I q) → ℂ) (w_II : (q : Fin m) → Fin (L_II q) → ℂ)
    (w_top : Fin (L' + 1) → ℂ) (I : Fin (m + 1) → Finset ℕ) (lam : Fin (m + 2) → ℂ)
    (hI : IsFodaManabeLabel k L_I L_II (L' + 1) I)
    (hmem : topRightCoord L_I (L' + 1) ∈ I (Fin.last m)) :
    (fun w : ℂ ↦ W_ell τ γ k L_I L_II (L' + 1) z w_I w_II
        (Function.update w_top (Fin.last L') w) I lam) ∈
      EllipticGamma.thetaSpace τ (k (Fin.last m))
        (psiEllTopChar τ γ k L_I L_II L' z I lam hτ) := by
  have hkpos := k_last_pos_of_mem hI hmem; have hkle := k_last_le hI
  let aLast : Fin (k (Fin.last m)) := ⟨k (Fin.last m) - 1, by omega⟩
  have haLast_eq : elemI I (Fin.last m) aLast = topRightCoord L_I (L' + 1) :=
    elemI_last_eq_topRightCoord hI hmem (by simp [aLast]; omega)
  let col := colorOfLabel L_I L_II (L' + 1) I; let M1 : Fin (m + 2) := Fin.last (m + 1)
  let c := col (topSiteCoord L_I (Fin.last L'))
  let pos : Fin (k (Fin.last m)) → ℕ :=
    fun a ↦ elemI I (Fin.last m) a - leftOffset L_I (Fin.last m)
  let Cc : Fin (k (Fin.last m)) → ℕ := fun a ↦
    colorCount L_I L_II (L' + 1) col (Fin.last m) (elemI I (Fin.last m) a)
      (col (elemI I (Fin.last m) a))
  let Cnext : Fin (k (Fin.last m)) → ℕ := fun a ↦
    colorCount L_I L_II (L' + 1) col (Fin.last m) (elemI I (Fin.last m) a) M1
  have hc_eq : col (elemI I (Fin.last m) aLast) = c := by
    dsimp only [c]; rw [haLast_eq, topSiteCoord_last_eq_topRight_ms]
  have hpos_last : pos aLast = L' + 1 := by
    dsimp only [pos]; rw [haLast_eq, topRightCoord_def, leftOffset_last]; omega
  have hpos_lt : ∀ a : Fin (k (Fin.last m)), a ≠ aLast → 1 ≤ pos a ∧ pos a ≤ L' := fun a ha ↦ by
    have hhat := elemI_last_mem_hatI hI a
    have hlt := elemI_last_lt_topRightCoord_of_mem hI hmem (a := a)
      (by have := a.2; have hne : a.1 ≠ k (Fin.last m) - 1 := fun hv ↦ ha (Fin.ext hv); omega)
    simp only [topRightCoord_def, leftOffset_last] at hhat hlt
    dsimp only [pos]; rw [leftOffset_last]; omega
  rw [show (fun w : ℂ ↦ W_ell τ γ k L_I L_II (L' + 1) z w_I w_II
        (Function.update w_top (Fin.last L') w) I lam) =
      ∑ σ ∈ (Finset.univ : Finset ((p : Fin (m + 1)) → Equiv.Perm (Fin (k p)))),
        fun w : ℂ ↦ ellipticTheta τ γ ^ (∑ p : Fin (m + 1), k p) *
          ((∏ r : Fin m, ellLower τ γ k L_I L_II (L' + 1) z w_I w_II I lam σ r) *
            ellTop τ γ k L_I L_II (L' + 1) z (Function.update w_top (Fin.last L') w) I lam σ) from
    by ext w; rw [Finset.sum_apply, W_ell_eq_layers, Finset.mul_sum]]
  refine Submodule.sum_mem _ fun σ _ ↦ ?_
  let zTop : Fin (k (Fin.last m)) → ℂ := fun a ↦ z (Fin.last m) (σ (Fin.last m) a)
  let roots : Fin (k (Fin.last m)) → ℂ := fun a ↦
    if a = aLast then zTop aLast + lam M1 - lam c + γ * ((Cc aLast : ℤ) - (Cnext aLast : ℤ) - 1)
    else zTop a - γ
  let fac : Fin (k (Fin.last m)) → ℂ := fun a ↦
    -(∏ i ∈ Finset.univ.filter (fun i : Fin (L' + 1) ↦ i.1 + 1 < pos a),
        ellipticTheta τ (zTop a - w_top i)) /
      ellipticTheta τ (lam (col (elemI I (Fin.last m) a)) - lam M1 + γ * (1 - (Cc a : ℤ))) *
    if a = aLast then 1 else
      ellipticTheta τ (zTop a - oneIdxVal w_top (pos a) + lam M1 -
          lam (col (elemI I (Fin.last m) a)) + γ * ((Cc a : ℤ) - (Cnext a : ℤ) - 1)) *
        ∏ j ∈ Finset.univ.filter (fun j : Fin L' ↦ pos a < j.1 + 1),
          ellipticTheta τ (zTop a - w_top j.castSucc - γ)
  have hfac : ∀ a w,
      (∏ i ∈ Finset.univ.filter (fun i : Fin (L' + 1) ↦ i.1 + 1 < pos a),
          ellipticTheta τ (zTop a - Function.update w_top (Fin.last L') w i)) *
        (ellipticTheta τ (zTop a - oneIdxVal (Function.update w_top (Fin.last L') w) (pos a) +
            lam M1 - lam (col (elemI I (Fin.last m) a)) + γ * ((Cc a : ℤ) - (Cnext a : ℤ) - 1)) /
          ellipticTheta τ (lam (col (elemI I (Fin.last m) a)) - lam M1 + γ * (1 - (Cc a : ℤ)))) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin (L' + 1) ↦ pos a < i.1 + 1),
          ellipticTheta τ (zTop a - Function.update w_top (Fin.last L') w i - γ)) =
        fac a * EllipticGamma.jacobiOddSeries τ (w - roots a) := fun a w ↦ by
    have hflt : (∏ i ∈ Finset.univ.filter (fun i : Fin (L' + 1) ↦ i.1 + 1 < pos a),
          ellipticTheta τ (zTop a - Function.update w_top (Fin.last L') w i)) =
        ∏ i ∈ Finset.univ.filter (fun i : Fin (L' + 1) ↦ i.1 + 1 < pos a),
          ellipticTheta τ (zTop a - w_top i) := Finset.prod_congr rfl fun i hi ↦ by
      have := (Finset.mem_filter.mp hi).2
      have hpos_le' : pos a ≤ L' + 1 :=
        if ha : a = aLast then by rw [ha, hpos_last] else (hpos_lt a ha).2.trans (Nat.le_succ L')
      rw [Function.update_of_ne (Fin.ne_of_val_ne (by simp only [Fin.val_last]; omega))]
    by_cases ha : a = aLast
    · have hone : oneIdxVal (Function.update w_top (Fin.last L') w) (pos aLast) = w := by
        rw [hpos_last, oneIdxVal_of_mem _ ⟨Nat.succ_pos L', le_rfl⟩]; exact Function.update_self ..
      have hneg : ellipticTheta τ (zTop aLast - w + lam M1 - lam c +
            γ * ((Cc aLast : ℤ) - (Cnext aLast : ℤ) - 1)) =
          -EllipticGamma.jacobiOddSeries τ (w - roots aLast) := by
        dsimp only [roots]; rw [ite_eq_left rfl, ← ellipticTheta_def, ← ellipticTheta_neg]
        congr 1; ring
      subst ha
      dsimp only [fac]
      rw [hflt, hone, hc_eq, hpos_last, prod_filter_fin_succ_gt_top, mul_one, hneg,
        ite_eq_left rfl]; ring
    · obtain ⟨hpos_ge, hpos_le⟩ := hpos_lt a ha
      have hone : oneIdxVal (Function.update w_top (Fin.last L') w) (pos a) =
          oneIdxVal w_top (pos a) := by
        rw [oneIdxVal_of_mem _ ⟨hpos_ge, hpos_le.trans (Nat.le_succ L')⟩,
          oneIdxVal_of_mem _ ⟨hpos_ge, hpos_le.trans (Nat.le_succ L')⟩,
          Function.update_of_ne (Fin.ne_of_val_ne (by simp only [Fin.val_last]; omega))]
      have hgt : (∏ i ∈ Finset.univ.filter (fun i : Fin (L' + 1) ↦ pos a < i.1 + 1),
            ellipticTheta τ (zTop a - Function.update w_top (Fin.last L') w i - γ)) =
          (-EllipticGamma.jacobiOddSeries τ (w - roots a)) *
            ∏ j ∈ Finset.univ.filter (fun j : Fin L' ↦ pos a < j.1 + 1),
              ellipticTheta τ (zTop a - w_top j.castSucc - γ) := by
        rw [prod_filter_fin_succ_gt hpos_le, Function.update_self]; congr 1
        · dsimp only [roots]; rw [ite_eq_right ha, ← ellipticTheta_def, ← ellipticTheta_neg]
          congr 1; ring
        · exact Finset.prod_congr rfl fun j _ ↦ by
            rw [Function.update_of_ne (Fin.castSucc_lt_last j).ne]
      rw [hflt, hone, hgt]; dsimp only [fac]; rw [ite_eq_right ha]; ring
  let Cσ : ℂ := ellipticTheta τ γ ^ (∑ p : Fin (m + 1), k p) *
    ((∏ r : Fin m, ellLower τ γ k L_I L_II (L' + 1) z w_I w_II I lam σ r) *
      ((∏ a : Fin (k (Fin.last m)), fac a) *
        ∏ a : Fin (k (Fin.last m)), ∏ b : Fin (k (Fin.last m)),
          if a < b then ellipticTheta τ (zTop a - zTop b + γ) / ellipticTheta τ (zTop a - zTop b)
          else 1))
  have hterm : (fun w : ℂ ↦ ellipticTheta τ γ ^ (∑ p : Fin (m + 1), k p) *
        ((∏ r : Fin m, ellLower τ γ k L_I L_II (L' + 1) z w_I w_II I lam σ r) *
          ellTop τ γ k L_I L_II (L' + 1) z (Function.update w_top (Fin.last L') w) I lam σ)) =
      Cσ • fun w : ℂ ↦ ∏ a : Fin (k (Fin.last m)),
        EllipticGamma.jacobiOddSeries τ (w - roots a) := funext fun w ↦ by
    have h1 := Finset.prod_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl fun a _ ↦ hfac a w
    dsimp only [zTop, pos, Cc, Cnext, M1, col] at h1
    dsimp only [Cσ, zTop, ellTop, Pi.smul_apply, smul_eq_mul]; rw [ellLayerWeight_def]
    simp only [Function.comp_apply]; rw [h1, Finset.prod_mul_distrib]; ring
  have hsum_roots : ∑ a : Fin (k (Fin.last m)), roots a =
      psiEllTopAlpha τ γ k L_I L_II L' z I lam := by
    have hsplit : ∀ a : Fin (k (Fin.last m)), roots a =
        (zTop a - γ) +
          if a = aLast then lam M1 - lam c + γ * ((Cc aLast : ℤ) - (Cnext aLast : ℤ)) else 0 :=
      fun a ↦ by by_cases h : a = aLast <;> simp [roots, h]; ring
    simp_rw [hsplit, zTop, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Equiv.sum_comp (σ (Fin.last m)) (z (Fin.last m)),
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hCc_eq : Cc aLast = colorCount L_I L_II (L' + 1) col (Fin.last m)
        (topRightCoord L_I (L' + 1)) c := by dsimp only [Cc]; rw [hc_eq, haLast_eq]
    have hCnext_eq : Cnext aLast = L' + 1 - k (Fin.last m) := by
      dsimp only [Cnext, M1]; rw [haLast_eq, colorCount_last_topRightCoord_last hI]
    rw [hCc_eq, hCnext_eq, Nat.cast_sub hkle, psiEllTopAlpha_def]
    dsimp only [c, M1, col]; push_cast; ring
  rw [hterm]
  refine (EllipticGamma.thetaSpace τ (k (Fin.last m))
    (psiEllTopChar τ γ k L_I L_II L' z I lam hτ)).smul_mem _ ?_
  exact EllipticGamma.prod_jacobiOddSeries_sub_mem_thetaSpace hτ roots
    (psiEllTopChar_one τ γ k L_I L_II L' z I lam hτ) (by rw [hsum_roots, psiEllTopChar_tau])

/-- Unconditional permutation symmetry of `W_ell` in `z (Fin.last m)`. -/
theorem W_ell_perm_top (τ γ : ℂ) {m : ℕ} (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ)
    (L_top : ℕ) (z : (p : Fin (m + 1)) → Fin (k p) → ℂ)
    (w_I : (q : Fin m) → Fin (L_I q) → ℂ) (w_II : (q : Fin m) → Fin (L_II q) → ℂ)
    (w_top : Fin L_top → ℂ) (I : Fin (m + 1) → Finset ℕ) (lam : Fin (m + 2) → ℂ)
    (τp : Equiv.Perm (Fin (k (Fin.last m)))) :
    W_ell τ γ k L_I L_II L_top
        (Function.update z (Fin.last m) (z (Fin.last m) ∘ τp)) w_I w_II w_top I lam =
      W_ell τ γ k L_I L_II L_top z w_I w_II w_top I lam := by
  let e : ((p : Fin (m + 1)) → Equiv.Perm (Fin (k p))) ≃
      ((p : Fin (m + 1)) → Equiv.Perm (Fin (k p))) :=
    ⟨fun σ ↦ Function.update σ (Fin.last m) (τp⁻¹ * σ (Fin.last m)),
     fun σ ↦ Function.update σ (Fin.last m) (τp * σ (Fin.last m)),
     fun σ ↦ by ext p; by_cases hp : p = Fin.last m <;> simp [hp],
     fun σ ↦ by ext p; by_cases hp : p = Fin.last m <;> simp [hp]⟩
  rw [W_ell_eq_layers, W_ell_eq_layers]; congr 1; rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hcomp : ∀ p : Fin (m + 1),
      Function.update z (Fin.last m) (z (Fin.last m) ∘ τp) p ∘ (e σ) p = z p ∘ σ p := fun p ↦ by
    by_cases hp : p = Fin.last m
    · subst hp; ext a; simp [e]
    · simp [e, hp]
  congr 1
  · exact Finset.prod_congr rfl fun r _ ↦ by dsimp only [ellLower]; rw [hcomp, hcomp]
  · dsimp only [ellTop]; rw [hcomp (Fin.last m)]

/-- Case B rightmost-column freezing for `W_ell`. -/
theorem W_ell_caseB (τ γ : ℂ) {m : ℕ} (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ)
    (L' : ℕ) (z : (p : Fin (m + 1)) → Fin (k p) → ℂ)
    (w_I : (q : Fin m) → Fin (L_I q) → ℂ) (w_II : (q : Fin m) → Fin (L_II q) → ℂ)
    (w_top : Fin (L' + 1) → ℂ) (I : Fin (m + 1) → Finset ℕ) (lam : Fin (m + 2) → ℂ)
    (hI : IsFodaManabeLabel k L_I L_II (L' + 1) I)
    (hnot : topRightCoord L_I (L' + 1) ∉ I (Fin.last m)) :
    W_ell τ γ k L_I L_II (L' + 1) z w_I w_II w_top I lam =
      (∏ a : Fin (k (Fin.last m)),
          ellipticTheta τ (z (Fin.last m) a - w_top (Fin.last L') - γ)) *
        W_ell τ γ k L_I L_II L' z w_I w_II (Fin.init w_top) (caseBLabel L_I (L' + 1) I) lam := by
  have hL1 : 1 ≤ L' + 1 := Nat.succ_pos L'; have hsub : L' + 1 - 1 = L' := rfl
  rw [W_ell_eq_layers, W_ell_eq_layers, mul_left_comm (∏ a : Fin (k (Fin.last m)), _)]
  congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hlow : (∏ r : Fin m, ellLower τ γ k L_I L_II (L' + 1) z w_I w_II I lam σ r) =
      ∏ r : Fin m, ellLower τ γ k L_I L_II L' z w_I w_II (caseBLabel L_I (L' + 1) I) lam σ r := by
    refine Finset.prod_congr rfl fun r _ ↦ ?_; dsimp only [ellLower]
    have hlam_eq := shiftedLambdaOfColor_caseBLabel hL1 hI hnot γ lam r.castSucc
    rw [hsub] at hlam_eq; rw [hlam_eq]
    refine ellLayerWeight_congr τ γ rfl rfl
      (fun a b hab ↦ congrArg (z r.castSucc ∘ σ r.castSucc) (Fin.ext hab))
      (fun i j hij ↦ congrArg _ (Fin.ext hij))
      (fun a b hab ↦ by
        obtain rfl : a = b := Fin.ext hab; exact (elemTildeI_caseBLabel hL1 hI hnot r a).symm)
      _ r.succ.castSucc
      (fun a b hab ↦ by
        obtain rfl : a = b := Fin.ext hab
        exact (colorOfLabel_elemI_caseBLabel hL1 hI hnot r.castSucc a).symm)
      (fun a b hab ↦ by
        obtain rfl : a = b := Fin.ext hab
        have hcol := colorOfLabel_elemI_caseBLabel hL1 hI hnot r.castSucc a
        have hcc := colorCount_elemI_caseBLabel hL1 hI hnot r.castSucc a
          (colorOfLabel_elemI_ne_last hI r.castSucc a)
        rw [hsub] at hcol hcc; rw [hcol]; exact hcc.symm)
      (fun a b hab ↦ by
        obtain rfl : a = b := Fin.ext hab
        exact (colorCount_elemI_caseBLabel hL1 hI hnot r.castSucc a
          (Fin.castSucc_lt_last r.succ).ne).symm)
  have htop : ellTop τ γ k L_I L_II (L' + 1) z w_top I lam σ =
      ellTop τ γ k L_I L_II L' z (Fin.init w_top) (caseBLabel L_I (L' + 1) I) lam σ *
        ∏ a : Fin (k (Fin.last m)),
          ellipticTheta τ (z (Fin.last m) a - w_top (Fin.last L') - γ) := by
    have hperm_prod := Equiv.prod_comp (σ (Fin.last m))
      (fun a ↦ ellipticTheta τ (z (Fin.last m) a - w_top (Fin.last L') - γ))
    dsimp only [ellTop]; rw [← hperm_prod, ellLayerWeight_def, ellLayerWeight_def]
    conv_rhs => rw [mul_right_comm]
    congr 1; rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun a _ ↦ ?_
    have hhat := elemI_last_mem_hatI hI a
    have hlt := lt_topRightCoord_of_mem_I_last hI hnot (elemI_mem hI (Fin.last m) a)
    have hpos_ge : 1 ≤ elemI I (Fin.last m) a - leftOffset L_I (Fin.last m) := by
      rw [leftOffset_last] at hhat ⊢; omega
    have hpos_le : elemI I (Fin.last m) a - leftOffset L_I (Fin.last m) ≤ L' := by
      rw [topRightCoord_def] at hlt; rw [leftOffset_last] at hhat ⊢; omega
    have hcol := colorOfLabel_elemI_caseBLabel hL1 hI hnot (Fin.last m) a
    have hcc := colorCount_elemI_caseBLabel hL1 hI hnot (Fin.last m) a
      (colorOfLabel_elemI_ne_last hI (Fin.last m) a)
    rw [hsub] at hcol hcc; conv_lhs at hcc => rw [← hcol]
    have hcnext := colorCount_caseBLabel_last_of_lt hI hnot hlt
    have hone : oneIdxVal w_top (elemI I (Fin.last m) a - leftOffset L_I (Fin.last m)) =
        oneIdxVal (Fin.init w_top)
          (elemI (caseBLabel L_I (L' + 1) I) (Fin.last m) a - leftOffset L_I (Fin.last m)) := by
      rw [elemI_caseBLabel_last, oneIdxVal_of_mem _ ⟨hpos_ge, hpos_le.trans (Nat.le_succ L')⟩,
        oneIdxVal_of_mem _ ⟨hpos_ge, hpos_le⟩]; rfl
    rw [prod_filter_fin_succ_lt (hpos_le.trans (Nat.le_succ L')),
      prod_filter_fin_succ_gt hpos_le, hone, ← hcc, ← hcol, ← hcnext, elemI_caseBLabel_last]
    simp only [Fin.init_def, Function.comp_apply]; ring
  rw [hlow, htop]; ring

end WEllProperties

/-! ### 4. Initial-condition and empty-top-layer reductions for `W_ell` -/

section WEllInitAndTopZero

private theorem ellLower_init_mid (τ γ : ℂ) {m' : ℕ} (k : Fin (m' + 2) → ℕ)
    (hk : k (Fin.last (m' + 1)) ≤ 1) (L_I L_II : Fin (m' + 1) → ℕ) (L_top L_top' : ℕ)
    (z : (p : Fin (m' + 2)) → Fin (k p) → ℂ)
    (w_I : (q : Fin (m' + 1)) → Fin (L_I q) → ℂ)
    (w_II : (q : Fin (m' + 1)) → Fin (L_II q) → ℂ)
    (I : Fin (m' + 2) → Finset ℕ) (J : Fin (m' + 1) → Finset ℕ) (lam : Fin (m' + 3) → ℂ)
    (σ' : (p : Fin (m' + 1)) → Equiv.Perm (Fin (initK k p))) (q' : Fin m')
    (hpos : ∀ (a : Fin (initK k q'.castSucc)) (b : Fin (k q'.castSucc.castSucc)), a.1 = b.1 →
      elemTildeI (initL_I L_I) (initL_II L_II) L_top' J q' a =
        elemTildeI L_I L_II L_top I q'.castSucc b)
    (hcol : ∀ (a : Fin (initK k q'.castSucc)) (b : Fin (k q'.castSucc.castSucc)), a.1 = b.1 →
      (colorOfLabel (initL_I L_I) (initL_II L_II) L_top' J (elemI J q'.castSucc a)).castSucc =
        colorOfLabel L_I L_II L_top I (elemI I q'.castSucc.castSucc b))
    (hlam : ∀ i : Fin (m' + 2),
      shiftedLambdaOfColor γ (initL_I L_I) (colorOfLabel (initL_I L_I) (initL_II L_II) L_top' J)
          (Fin.init (shiftedLambdaOfColor γ L_I (colorOfLabel L_I L_II L_top I) lam
            (Fin.last m').castSucc)) q'.castSucc i =
        shiftedLambdaOfColor γ L_I (colorOfLabel L_I L_II L_top I) lam q'.castSucc.castSucc
          i.castSucc)
    (hCc : ∀ (a : Fin (initK k q'.castSucc)) (b : Fin (k q'.castSucc.castSucc))
        (l : Fin (m' + 2)), a.1 = b.1 →
      colorCount (initL_I L_I) (initL_II L_II) L_top'
          (colorOfLabel (initL_I L_I) (initL_II L_II) L_top' J) q'.castSucc
          (elemI J q'.castSucc a) l =
        colorCount L_I L_II L_top (colorOfLabel L_I L_II L_top I) q'.castSucc.castSucc
          (elemI I q'.castSucc.castSucc b) l.castSucc) :
    let lamNext := Fin.init (shiftedLambdaOfColor γ L_I (colorOfLabel L_I L_II L_top I) lam
      (Fin.last m').castSucc)
    ellLower τ γ (initK k) (initL_I L_I) (initL_II L_II) L_top'
        (fun q a ↦ z q.castSucc (Fin.cast (initK_apply k q) a))
        (fun q j ↦ w_I q.castSucc (Fin.cast (initL_I_apply L_I q) j))
        (fun q j ↦ w_II q.castSucc (Fin.cast (initL_II_apply L_II q) j)) J lamNext σ' q' =
      ellLower τ γ k L_I L_II L_top z w_I w_II I lam (initPermEquiv k hk σ') q'.castSucc := by
  dsimp only [ellLower]
  have hK₂ : initK k q'.succ = k q'.castSucc.succ := by rw [initK_apply, Fin.castSucc_succ]
  refine ellLayerWeight_congr_map τ γ (initK_apply k q'.castSucc)
    (by rw [initL_I_apply, initL_II_apply, hK₂]) Fin.castSucc
    (fun a b hab ↦ dep_fin_eq z rfl (initPermEquiv_val_eq k hk σ' rfl a b hab).symm)
    (fun _ _ hij ↦ ellMergedVarFin_congr hij (initL_I_apply L_I q') hK₂ (initL_II_apply L_II q')
      (fun a b hab ↦ congrArg (w_I q'.castSucc) (Fin.ext hab))
      (fun a b hab ↦ dep_fin_eq z (Fin.castSucc_succ q')
        (initPermEquiv_val_eq k hk σ' (Fin.castSucc_succ q') a b hab).symm)
      (fun a b hab ↦ congrArg (w_II q'.castSucc) (Fin.ext hab)))
    hpos hlam (Fin.ext (by simp)) hcol
    (fun a b hab ↦ (hCc a b _ hab).trans (by rw [hcol a b hab]))
    (fun a b hab ↦ (hCc a b q'.succ.castSucc hab).trans
      (by rw [show q'.succ.castSucc.castSucc = q'.castSucc.succ.castSucc from Fin.ext (by simp)]))

private theorem ellLowLast_init_congr (τ γ : ℂ) {m' : ℕ} (k : Fin (m' + 2) → ℕ)
    (hk : k (Fin.last (m' + 1)) ≤ 1) (L_I L_II : Fin (m' + 1) → ℕ) (L_top L_top' nMid : ℕ)
    (hTop' : L_top' = L_I (Fin.last m') + nMid + L_II (Fin.last m'))
    (hK₂ : nMid = k (Fin.last m').succ)
    (z : (p : Fin (m' + 2)) → Fin (k p) → ℂ) (u : Fin nMid → ℂ)
    (w_I : (q : Fin (m' + 1)) → Fin (L_I q) → ℂ)
    (w_II : (q : Fin (m' + 1)) → Fin (L_II q) → ℂ)
    (I : Fin (m' + 2) → Finset ℕ) (J : Fin (m' + 1) → Finset ℕ) (lam : Fin (m' + 3) → ℂ)
    (σ' : (p : Fin (m' + 1)) → Equiv.Perm (Fin (initK k p)))
    (hu : ∀ a b, a.1 = b.1 →
      u a = z (Fin.last m').succ (initPermEquiv k hk σ' (Fin.last m').succ b))
    (hpos : ∀ (a : Fin (initK k (Fin.last m'))) (b : Fin (k (Fin.last m').castSucc)), a.1 = b.1 →
      elemI J (Fin.last m') a - leftOffset (initL_I L_I) (Fin.last m') =
        elemTildeI L_I L_II L_top I (Fin.last m') b)
    (hcol : ∀ (a : Fin (initK k (Fin.last m'))) (b : Fin (k (Fin.last m').castSucc)), a.1 = b.1 →
      (colorOfLabel (initL_I L_I) (initL_II L_II) L_top' J (elemI J (Fin.last m') a)).castSucc =
        colorOfLabel L_I L_II L_top I (elemI I (Fin.last m').castSucc b))
    (hCc : ∀ (a : Fin (initK k (Fin.last m'))) (b : Fin (k (Fin.last m').castSucc))
        (l : Fin (m' + 2)), a.1 = b.1 →
      colorCount (initL_I L_I) (initL_II L_II) L_top'
          (colorOfLabel (initL_I L_I) (initL_II L_II) L_top' J) (Fin.last m')
          (elemI J (Fin.last m') a) l =
        colorCount L_I L_II L_top (colorOfLabel L_I L_II L_top I) (Fin.last m').castSucc
          (elemI I (Fin.last m').castSucc b) l.castSucc) :
    let lamNext := Fin.init (shiftedLambdaOfColor γ L_I (colorOfLabel L_I L_II L_top I) lam
      (Fin.last m').castSucc)
    ellTop τ γ (initK k) (initL_I L_I) (initL_II L_II) L_top'
        (fun q a ↦ z q.castSucc (Fin.cast (initK_apply k q) a))
        (mergedVarFin (w_I (Fin.last m')) u (w_II (Fin.last m')) ∘ Fin.cast hTop') J lamNext σ' =
      ellLower τ γ k L_I L_II L_top z w_I w_II I lam (initPermEquiv k hk σ') (Fin.last m') := by
  dsimp only [ellTop, ellLower]
  refine ellLayerWeight_congr_map τ γ (initK_apply k (Fin.last m')) (by rw [hTop', hK₂])
    Fin.castSucc
    (fun a b hab ↦ dep_fin_eq z rfl (initPermEquiv_val_eq k hk σ' rfl a b hab).symm)
    (fun _ _ hij ↦ by
      dsimp only [Function.comp_apply]
      exact ellMergedVarFin_congr hij rfl hK₂ rfl
        (fun a b hab ↦ congrArg (w_I (Fin.last m')) (Fin.ext hab)) hu
        (fun a b hab ↦ congrArg (w_II (Fin.last m')) (Fin.ext hab)))
    hpos (fun _ ↦ rfl) (Fin.ext (by simp)) hcol
    (fun a b hab ↦ (hCc a b _ hab).trans (by rw [hcol a b hab]))
    (fun a b hab ↦ (hCc a b (Fin.last (m' + 1)) hab).trans
      (by rw [show (Fin.last (m' + 1) : Fin (m' + 2)).castSucc = (Fin.last m').succ.castSucc
        from Fin.ext (by simp)]))

/-- Initial-condition reduction for `W_ell` with `m = m' + 1` layers and
`k (Fin.last (m' + 1)) = 1`. -/
theorem W_ell_initCond (τ γ : ℂ) {m' : ℕ} (k : Fin (m' + 2) → ℕ)
    (hk : k (Fin.last (m' + 1)) = 1) (L_I L_II : Fin (m' + 1) → ℕ) (L' : ℕ)
    (z : (p : Fin (m' + 2)) → Fin (k p) → ℂ) (w_I : (q : Fin (m' + 1)) → Fin (L_I q) → ℂ)
    (w_II : (q : Fin (m' + 1)) → Fin (L_II q) → ℂ) (w_top : Fin (L' + 1) → ℂ)
    (I : Fin (m' + 2) → Finset ℕ) (lam : Fin (m' + 3) → ℂ)
    (hI : IsFodaManabeLabel k L_I L_II (L' + 1) I)
    (hmem : topRightCoord L_I (L' + 1) ∈ I (Fin.last (m' + 1))) :
    let a0 : Fin (k (Fin.last (m' + 1))) := Fin.cast hk.symm 0
    let M1 := Fin.last (m' + 2)
    let c := colorOfLabel L_I L_II (L' + 1) I (topSiteCoord L_I (Fin.last L'))
    let lamNext : Fin (m' + 2) → ℂ :=
      Fin.init (shiftedLambdaOfColor γ L_I (colorOfLabel L_I L_II (L' + 1) I) lam
        (Fin.last m').castSucc)
    W_ell τ γ k L_I L_II (L' + 1) z w_I w_II w_top I lam =
      (ellipticTheta τ γ *
          ellipticTheta τ (z (Fin.last (m' + 1)) a0 - w_top (Fin.last L') +
            lam M1 - lam c - γ * (L' : ℂ)) /
          ellipticTheta τ (lam c - lam M1)) *
        (∏ j : Fin L', ellipticTheta τ (z (Fin.last (m' + 1)) a0 - w_top j.castSucc)) *
        W_ell τ γ (initK k) (initL_I L_I) (initL_II L_II) (initL_top L_I L_II)
          (fun q a ↦ z q.castSucc (Fin.cast (initK_apply k q) a))
          (fun q j ↦ w_I q.castSucc (Fin.cast (initL_I_apply L_I q) j))
          (fun q j ↦ w_II q.castSucc (Fin.cast (initL_II_apply L_II q) j))
          (mergedVarFin (w_I (Fin.last m')) (fun _ : Fin 1 ↦ z (Fin.last (m' + 1)) a0)
            (w_II (Fin.last m')) ∘ Fin.cast (initL_top_def L_I L_II))
          (initCondLabel L_I (L' + 1) I) lamNext := by
  dsimp only
  have hL1 : 1 ≤ L' + 1 := Nat.succ_pos L'
  let a0 : Fin (k (Fin.last (m' + 1))) := Fin.cast hk.symm 0
  let c := colorOfLabel L_I L_II (L' + 1) I (topSiteCoord L_I (Fin.last L'))
  have ha0_eq : ∀ a : Fin (k (Fin.last (m' + 1))), a = a0 := fun a ↦
    Fin.ext (by have := a.2; simp only [a0, Fin.val_cast, Fin.val_zero]; omega)
  let e := initPermEquiv k hk.le
  have hpow : ellipticTheta τ γ ^ (∑ p : Fin (m' + 2), k p) =
      ellipticTheta τ γ * ellipticTheta τ γ ^ (∑ p : Fin (m' + 1), initK k p) := by
    rw [Fin.sum_univ_castSucc, hk, add_comm, pow_add, pow_one]; simp only [initK_apply]
  rw [W_ell_eq_layers, W_ell_eq_layers, ← Equiv.sum_comp e, hpow,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ' _ ↦ ?_
  have htop : ellTop τ γ k L_I L_II (L' + 1) z w_top I lam (e σ') =
      (∏ j : Fin L', ellipticTheta τ (z (Fin.last (m' + 1)) a0 - w_top j.castSucc)) *
        (ellipticTheta τ (z (Fin.last (m' + 1)) a0 - w_top (Fin.last L') +
            lam (Fin.last (m' + 2)) - lam c - γ * (L' : ℂ)) /
          ellipticTheta τ (lam c - lam (Fin.last (m' + 2)))) := by
    dsimp only [ellTop]; rw [ellLayerWeight_one τ γ hk]
    have ha_elem : elemI I (Fin.last (m' + 1)) a0 = topRightCoord L_I (L' + 1) :=
      elemI_last_eq_topRightCoord hI hmem (by simp [a0, hk])
    have hpos : elemI I (Fin.last (m' + 1)) a0 - leftOffset L_I (Fin.last (m' + 1)) = L' + 1 := by
      rw [ha_elem, topRightCoord_def, leftOffset_last]; omega
    have hone : oneIdxVal w_top (L' + 1) = w_top (Fin.last L') := by
      rw [oneIdxVal_of_mem _ ⟨hL1, le_rfl⟩]; rfl
    have hc_eq : colorOfLabel L_I L_II (L' + 1) I (elemI I (Fin.last (m' + 1)) a0) = c := by
      dsimp only [c]; rw [ha_elem, topSiteCoord_last_eq_topRight_ms]
    have hcc : colorCount L_I L_II (L' + 1) (colorOfLabel L_I L_II (L' + 1) I)
        (Fin.last (m' + 1)) (elemI I (Fin.last (m' + 1)) a0)
        (colorOfLabel L_I L_II (L' + 1) I (elemI I (Fin.last (m' + 1)) a0)) = 1 := by
      rw [ha_elem]; exact colorCount_last_topRightCoord_self_of_k_one hI hL1 hk hmem
    have hcn : colorCount L_I L_II (L' + 1) (colorOfLabel L_I L_II (L' + 1) I)
        (Fin.last (m' + 1)) (elemI I (Fin.last (m' + 1)) a0) (Fin.last (m' + 2)) = L' := by
      rw [ha_elem, colorCount_last_topRightCoord_last hI, hk]; omega
    simp only [Function.comp_apply]
    rw [ha0_eq ((e σ') (Fin.last (m' + 1)) a0), hpos, prod_filter_fin_succ_top,
      prod_filter_fin_succ_gt_top, mul_one, hone, hcc, hc_eq, hcn]
    push_cast; congr 2
    · congr 1; ring
    · congr 1; ring
  have hmid := Finset.prod_congr rfl fun (q' : Fin m') (_ : q' ∈ Finset.univ) ↦
    ellLower_init_mid τ γ k hk.le L_I L_II (L' + 1) (initL_top L_I L_II) z w_I w_II I
      (initCondLabel L_I (L' + 1) I) lam σ' q'
      (fun _ _ hab ↦ elemTildeI_initCondLabel hL1 hI hk hmem q' hab)
      (fun _ _ hab ↦ colorOfLabel_elemI_initCondLabel hL1 hI hk hmem q'.castSucc hab)
      (fun i ↦ shiftedLambdaOfColor_initCondLabel hL1 hI hk hmem γ lam q'.castSucc i)
      (fun _ _ l hab ↦ colorCount_elemI_initCondLabel hL1 hI hk hmem q'.castSucc hab l)
  have hlow_last := ellLowLast_init_congr τ γ k hk.le L_I L_II (L' + 1) (initL_top L_I L_II) 1
    (initL_top_def L_I L_II) (by rw [Fin.succ_last, hk]) z
    (fun _ : Fin 1 ↦ z (Fin.last (m' + 1)) a0) w_I w_II I (initCondLabel L_I (L' + 1) I) lam σ'
    (fun _ b _ ↦ dep_fin_eq z (Fin.succ_last m').symm (by
      have := lt_of_lt_of_eq b.2 ((congrArg k (Fin.succ_last m')).trans hk)
      simp [a0]; omega))
    (fun _ _ hab ↦ by rw [elemI_initCondLabel_last hL1 hI hk hmem hab]; omega)
    (fun _ _ hab ↦ colorOfLabel_elemI_initCondLabel hL1 hI hk hmem (Fin.last m') hab)
    (fun _ _ l hab ↦ colorCount_elemI_initCondLabel hL1 hI hk hmem (Fin.last m') hab l)
  rw [Fin.prod_univ_castSucc, htop, ← hmid, ← hlow_last]; ring

/-- Initial-condition evaluation for `W_ell` with `m = 0` (`1` layer) and `k 0 = 1`. -/
theorem W_ell_zero_initCond (τ γ : ℂ) (k : Fin 1 → ℕ) (hk : k 0 = 1) (L' : ℕ)
    (z : (p : Fin 1) → Fin (k p) → ℂ) (w_top : Fin (L' + 1) → ℂ) (I : Fin 1 → Finset ℕ)
    (lam : Fin 2 → ℂ)
    (hI : IsFodaManabeLabel k (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (L' + 1) I)
    (hmem : L' + 1 ∈ I 0) :
    let a0 : Fin (k 0) := Fin.cast hk.symm 0
    W_ell τ γ k (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (L' + 1) z
        (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) w_top I lam =
      (ellipticTheta τ γ *
          ellipticTheta τ (z 0 a0 - w_top (Fin.last L') + lam 1 - lam 0 - γ * (L' : ℂ)) /
          ellipticTheta τ (lam 0 - lam 1)) *
        ∏ j : Fin L', ellipticTheta τ (z 0 a0 - w_top j.castSucc) := by
  dsimp only
  let z0 : Fin 0 → ℕ := fun q ↦ Fin.elim0 q; let a0 : Fin (k 0) := Fin.cast hk.symm 0
  have hpow : ellipticTheta τ γ ^ (∑ p : Fin 1, k p) = ellipticTheta τ γ := by
    rw [Fin.sum_univ_one, hk, pow_one]
  rw [W_ell_eq_layers, hpow, sum_perm_fin1 hk.le, Fin.prod_univ_zero, one_mul]
  dsimp only [ellTop]; rw [Fin.last_zero, ellLayerWeight_one τ γ hk]
  have hmem' : topRightCoord z0 (L' + 1) ∈ I (Fin.last 0) := by
    simpa [z0, topRightCoord_def] using hmem
  have ha_elem : elemI I 0 a0 = topRightCoord z0 (L' + 1) :=
    elemI_last_eq_topRightCoord hI hmem' (by simp [a0, hk])
  have hpos : elemI I 0 a0 - leftOffset z0 0 = L' + 1 := by
    rw [ha_elem, topRightCoord_def, leftOffset_zero, Fin.sum_univ_zero]; omega
  have hone : oneIdxVal w_top (L' + 1) = w_top (Fin.last L') := by
    rw [oneIdxVal_of_mem _ ⟨Nat.succ_pos L', le_rfl⟩]; rfl
  have hc0 : colorOfLabel z0 z0 (L' + 1) I (elemI I 0 a0) = 0 := by
    rw [ha_elem]
    have hne := (colorOfLabel_topRightCoord_eq_last_iff (Nat.succ_pos L') hI).not.mpr
      (not_not.mpr hmem')
    have hlt := (colorOfLabel z0 z0 (L' + 1) I (topRightCoord z0 (L' + 1))).2
    have hnv : (colorOfLabel z0 z0 (L' + 1) I (topRightCoord z0 (L' + 1))).1 ≠ 1 :=
      fun hv ↦ hne (Fin.ext hv)
    exact Fin.ext (by simp only [Fin.val_zero]; omega)
  have hcc : colorCount z0 z0 (L' + 1) (colorOfLabel z0 z0 (L' + 1) I) 0 (elemI I 0 a0)
      (colorOfLabel z0 z0 (L' + 1) I (elemI I 0 a0)) = 1 := by
    have h := colorCount_last_topRightCoord_self_of_k_one hI (Nat.succ_pos L') hk hmem'
    rwa [← ha_elem] at h
  have hcn : colorCount z0 z0 (L' + 1) (colorOfLabel z0 z0 (L' + 1) I) 0 (elemI I 0 a0) 1 = L' := by
    change colorCount z0 z0 (L' + 1) (colorOfLabel z0 z0 (L' + 1) I) (Fin.last 0)
      (elemI I (Fin.last 0) a0) (Fin.last 1) = L'
    rw [show elemI I (Fin.last 0) a0 = topRightCoord z0 (L' + 1) from ha_elem,
      colorCount_last_topRightCoord_last hI, Fin.last_zero, hk]; omega
  simp only [Function.comp_apply, Equiv.Perm.coe_one, id_eq]
  rw [hpos, prod_filter_fin_succ_top, prod_filter_fin_succ_gt_top, mul_one, hone,
    show (Fin.last 1 : Fin 2) = 1 from rfl, hcc, hc0, hcn]
  push_cast; ring

/-- Empty-top-layer reduction for `W_ell` with `m = m' + 1` layers and `L_top = 0`. -/
theorem W_ell_topZero (τ γ : ℂ) {m' : ℕ} (k : Fin (m' + 2) → ℕ) (L_I L_II : Fin (m' + 1) → ℕ)
    (z : (p : Fin (m' + 2)) → Fin (k p) → ℂ) (w_I : (q : Fin (m' + 1)) → Fin (L_I q) → ℂ)
    (w_II : (q : Fin (m' + 1)) → Fin (L_II q) → ℂ) (w_top : Fin 0 → ℂ)
    (I : Fin (m' + 2) → Finset ℕ) (lam : Fin (m' + 3) → ℂ)
    (hI : IsFodaManabeLabel k L_I L_II 0 I) :
    let lamNext : Fin (m' + 2) → ℂ :=
      Fin.init (shiftedLambdaOfColor γ L_I (colorOfLabel L_I L_II 0 I) lam (Fin.last m').castSucc)
    W_ell τ γ k L_I L_II 0 z w_I w_II w_top I lam =
      W_ell τ γ (initK k) (initL_I L_I) (initL_II L_II) (topZeroL_top L_I L_II)
        (fun q a ↦ z q.castSucc (Fin.cast (initK_apply k q) a))
        (fun q j ↦ w_I q.castSucc (Fin.cast (initL_I_apply L_I q) j))
        (fun q j ↦ w_II q.castSucc (Fin.cast (initL_II_apply L_II q) j))
        (mergedVarFin (w_I (Fin.last m')) Fin.elim0 (w_II (Fin.last m')) ∘
          Fin.cast (topZeroL_top_def L_I L_II))
        (topZeroLabel I) lamNext := by
  dsimp only
  have hk : k (Fin.last (m' + 1)) = 0 := (eq_empty_of_L_top_zero hI rfl).2
  let e := initPermEquiv k (by omega)
  have hsum_k : (∑ p : Fin (m' + 2), k p) = ∑ p : Fin (m' + 1), initK k p := by
    rw [Fin.sum_univ_castSucc, hk, add_zero]; simp only [initK_apply]
  rw [W_ell_eq_layers, W_ell_eq_layers, ← Equiv.sum_comp e, hsum_k]; congr 1
  refine Finset.sum_congr rfl fun σ' _ ↦ ?_
  have htop : ellTop τ γ k L_I L_II 0 z w_top I lam (e σ') = 1 :=
    ellLayerWeight_zero τ γ hk _ _ _ _ _ _ _ _
  have hmid := Finset.prod_congr rfl fun (q' : Fin m') (_ : q' ∈ Finset.univ) ↦
    ellLower_init_mid τ γ k (by omega) L_I L_II 0 (topZeroL_top L_I L_II) z w_I w_II I
      (topZeroLabel I) lam σ' q'
      (fun _ _ hab ↦ elemTildeI_topZeroLabel L_I L_II I q' hab)
      (fun _ _ hab ↦ by rw [elemI_topZeroLabel I q'.castSucc hab, colorOfLabel_topZeroLabel])
      (fun i ↦ shiftedLambdaOfColor_topZeroLabel L_I L_II I γ lam q'.castSucc i)
      (fun _ _ l hab ↦ by rw [elemI_topZeroLabel I q'.castSucc hab, colorCount_topZeroLabel])
  have hlow_last := ellLowLast_init_congr τ γ k (by omega) L_I L_II 0 (topZeroL_top L_I L_II) 0
    (by rw [topZeroL_top_def, add_zero]) (by rw [Fin.succ_last, hk]) z Fin.elim0 w_I w_II I
    (topZeroLabel I) lam σ' (fun a _ ↦ Fin.elim0 a)
    (fun _ _ hab ↦ by rw [elemI_topZeroLabel_last hI hab]; omega)
    (fun _ _ hab ↦ by rw [elemI_topZeroLabel I (Fin.last m') hab, colorOfLabel_topZeroLabel])
    (fun _ _ l hab ↦ by rw [elemI_topZeroLabel I (Fin.last m') hab, colorCount_topZeroLabel])
  rw [htop, mul_one, Fin.prod_univ_castSucc, hmid, hlow_last]

/-- Empty-top-layer evaluation for `W_ell` with `m = 0` (`1` layer) and `L_top = 0`. -/
theorem W_ell_zero_topZero (τ γ : ℂ) (k : Fin 1 → ℕ) (z : (p : Fin 1) → Fin (k p) → ℂ)
    (w_top : Fin 0 → ℂ) (I : Fin 1 → Finset ℕ) (lam : Fin 2 → ℂ)
    (hI : IsFodaManabeLabel k (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) 0 I) :
    W_ell τ γ k (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) 0 z
      (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) w_top I lam = 1 := by
  have hk : k 0 = 0 := (eq_empty_of_L_top_zero hI rfl).2
  have hpow : ellipticTheta τ γ ^ (∑ p : Fin 1, k p) = 1 := by
    rw [Fin.sum_univ_one, hk, pow_zero]
  rw [W_ell_eq_layers, hpow, one_mul, sum_perm_fin1 (by omega), Fin.prod_univ_zero, one_mul]
  dsimp only [ellTop]; exact ellLayerWeight_zero τ γ (by simpa using hk) _ _ _ _ _ _ _ _

end WEllInitAndTopZero

end Papers.arxiv_2412_13561
