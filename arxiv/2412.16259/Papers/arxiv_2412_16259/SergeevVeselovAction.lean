module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian M. Musson, "Young diagrams, deformed
   Calogero-Moser systems and Cayley graphs", arXiv:2412.16259 (v1),
   https://arxiv.org/abs/2412.16259. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2412_16259.EquivClassesPoset

/-!
# The Sergeev-Veselov Functor $SV$, Augmented Matrices, and the Map $x : X \to \mathbb{Z}^{n|m}$

This module formalizes Subsections 1.5, 2.1, 3.1, 3.2, and 3.3 of Ian M. Musson,
*Young diagrams, deformed Calogero-Moser systems and Cayley graphs* (`arXiv:2412.16259v1`):

1. **The Sergeev-Veselov functor $SV : \mathfrak{T}_{\mathrm{iso}} \to
   \mathcal{S}(\mathbb{Z}^{n|m})$** (Subsections 1.5 & 3.1):
   hyperplanes $\Pi_{\pm\alpha}$ (`svHyperplane`, `\eqref{e99}`), root shift vectors $v_\alpha =
   n \varepsilon_i - m \delta_j$ (`svRootVec`), reflection bijections $\tau_{\pm\alpha}$
   (`svStep`, `\eqref{e9}`), and the groupoid action `svAction` (`\eqref{e11}`).
2. **Rotation operators $\nu, \eta$ on $\mathbb{Z}^{n|m}$ and equivariance** (Subsection 2.1):
   permutations `nuVecPerm`, `etaVecPerm`, `rotVec` (`\eqref{e67l}`) and commutation with
   $\tau_{\pm\alpha}$ (`\eqref{bc1}`).
3. **The orbit $\mathbf{O}$, base vectors $\Lambda_0^{(k)}$, and augmented matrix
   $\mathbb{A}(\Lambda)$** (Subsections 3.1 & 3.2):
   `baseLambda0` (`\eqref{e7}`), `baseLambda0Shift` (`\eqref{e7a}`), `svOrbit` ($\mathbf{O}$),
   `svMat` (`\mathbb{A}(\Lambda)`, `\eqref{Adef}`), Lemma `\ref{l73}` (`svMat_eq_iff`),
   residue completeness on orbits (Lemma `\ref{fj}`), and uniqueness of zeros in each row and
   column of $\mathbb{A}(\Lambda)$ for $\Lambda \in \mathbf{O}$ (Corollary `\ref{coD}`).
4. **The map $x : X \to \mathbb{Z}^{n|m}$** (Subsection 3.3):
   `partToSuperVec` (`\eqref{e69}`, `\eqref{e67a}`, `\eqref{e67b}`), row/column difference
   identities (`\eqref{e67d}`, `\eqref{e67c}`), hyperplane and reflection compatibility
   (Lemma `\ref{abc}`, `\eqref{abc1}`), and orbit membership $x(\lambda) \in \mathbf{O}$,
   $\Lambda_0^{(kn)} \in \mathbf{O}$ (Corollary `\ref{aed}`).

## Main declarations

- `Papers.arxiv_2412_16259.svRootVec`, `Papers.arxiv_2412_16259.svHyperplane`,
  `Papers.arxiv_2412_16259.svStep`, `Papers.arxiv_2412_16259.svAction` (`\eqref{e11}`),
  `Papers.arxiv_2412_16259.svAction_eq_svScaledAction`,
  `Papers.arxiv_2412_16259.svWeylActionℤ`, `svWeylActionℤ_def`.
- `Papers.arxiv_2412_16259.rotVec`, `Papers.arxiv_2412_16259.svStep_rotVec_neg` (`\eqref{bc1}`).
- `Papers.arxiv_2412_16259.baseLambda0`, `Papers.arxiv_2412_16259.svOrbit`,
  `Papers.arxiv_2412_16259.svMat`, `Papers.arxiv_2412_16259.svMat_eq_iff` (Lemma `\ref{l73}`),
  `Papers.arxiv_2412_16259.completeResidues_svOrbit`,
  `Papers.arxiv_2412_16259.completeResidues_svWeylOrbit` (Lemma `\ref{fj}`),
  `Papers.arxiv_2412_16259.svMat_at_most_one_zero` (Corollary `\ref{coD}`).
- `Papers.arxiv_2412_16259.partToSuperVec`,
  `Papers.arxiv_2412_16259.partToSuperVec_mem_svHyperplane_of_outer`,
  `Papers.arxiv_2412_16259.partToSuperVec_mem_svHyperplane_of_inner`,
  `Papers.arxiv_2412_16259.partToSuperVec_cornerStep` (Lemma `\ref{abc}`),
  `Papers.arxiv_2412_16259.partToSuperVec_mem_svOrbit`,
  `Papers.arxiv_2412_16259.baseLambda0_add_mul_mn_mem_svOrbit` (Corollary `\ref{aed}`).

## Source correspondence

- `main.tex` (`arXiv:2412.16259v1`, Subsection 1.5 `\label{itr6}`,
  Subsection 2.1 `\label{roo}`, Subsections 3.1–3.3 `\label{aog11}`, `\label{fi}`, `\label{coL}`,
  Lemmas `\ref{l73}`, `\ref{fj}`, `\ref{abc}`, Corollaries `\ref{coD}`, `\ref{aed}`,
  equations `\eqref{e11}`, `\eqref{e99}`, `\eqref{e9}`, `\eqref{bc1}`, `\eqref{e7}`,
  `\eqref{Adef}`, `\eqref{e7a}`, `\eqref{e69}`, `\eqref{e67a}`, `\eqref{e67b}`, `\eqref{abc1}`).
-/

@[expose] public section

namespace Papers.arxiv_2412_16259

open CategoryTheory LieSuperalgebra

section SergeevVeselovFunctor

/-- Shift vector $v_\alpha = n \varepsilon_i - m \delta_j \in \mathbb{Z}^{n|m}$ for an
isotropic root $\alpha = \pm(\varepsilon_i - \delta_j) \in \Delta_{\mathrm{iso}}$. -/
def svRootVec {n m : ℕ} (r : IsoRoot n m) : SuperVec ℤ n m :=
  (fun k ↦ if k = r.row then (n : ℤ) else 0, fun k ↦ if k = r.col then (m : ℤ) else 0)

theorem superForm_svRootVec {n m : ℕ} (r : IsoRoot n m) :
    superForm (svRootVec r) (rootVec ℤ r.row r.col) = (n : ℤ) - (m : ℤ) := by
  simp [superForm_root_eq, svRootVec]

/-- Hyperplane $\Pi_{\pm\alpha} \subseteq \mathbb{Z}^{n|m}$:
$\Pi_\alpha = \{\Lambda \mid (\Lambda, \alpha) = 0\}$ and
$\Pi_{-\alpha} = \{\Lambda \mid (\Lambda, \alpha) = n - m\}$ for $\alpha \in \Delta_1^+$. -/
def svHyperplane (n m : ℕ) (r : IsoRoot n m) : Set (SuperVec ℤ n m) :=
  { lam | superForm lam (rootVec ℤ r.row r.col) =
      if r.isPos then 0 else (n : ℤ) - (m : ℤ) }

/-- Reflection map $\tau_{\pm\alpha}(\Lambda) = \Lambda \pm v_\alpha$ on $\mathbb{Z}^{n|m}$. -/
def svStep {n m : ℕ} (r : IsoRoot n m) (lam : SuperVec ℤ n m) : SuperVec ℤ n m :=
  if r.isPos then lam + svRootVec r else lam - svRootVec r

theorem svStep_mem {n m : ℕ} {r : IsoRoot n m} {lam : SuperVec ℤ n m}
    (h : lam ∈ svHyperplane n m r) :
    svStep r lam ∈ svHyperplane n m r.negate := by
  rcases r with ⟨b, i, j⟩
  cases b <;> simp only [svHyperplane, svStep, IsoRoot.negate_def, Bool.not_true, Bool.not_false,
    ↓reduceIte, Bool.false_eq_true, Set.mem_ofPred_eq, superForm_root_eq, svRootVec,
    Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Pi.sub_apply, Pi.add_apply] at h ⊢
  · linarith
  · linarith

theorem svStep_negate_self {n m : ℕ} {r : IsoRoot n m} {lam : SuperVec ℤ n m} :
    svStep r.negate (svStep r lam) = lam := by
  rcases r with ⟨b, i, j⟩
  cases b <;> simp [svStep, IsoRoot.negate_def, svRootVec]

/-- The Sergeev-Veselov groupoid action
$SV : \mathfrak{T}_{\mathrm{iso}} \to \mathcal{S}(\mathbb{Z}^{n|m})$ at scaled parameters
$(p, q) = (m, n)$ (corresponding to $\kappa = -m/n$ when $n > 0$). -/
def svAction (n m : ℕ) : SymmGroupoidAction (IsoRoot n m) (SuperVec ℤ n m) where
  obj r := ⟨svHyperplane n m r⟩
  map {r s} f :=
    { toEquiv :=
        { toFun := fun x ↦
            ⟨if f.1 then svStep r x.1 else x.1, by
              rcases f with ⟨b, rfl⟩
              cases b
              · exact x.2
              · exact svStep_mem x.2⟩
          invFun := fun y ↦
            ⟨if f.1 then svStep s y.1 else y.1, by
              rcases f with ⟨b, rfl⟩
              cases b
              · exact y.2
              · simpa [IsoRoot.negate_negate] using svStep_mem y.2⟩
          left_inv := fun x ↦ by
            apply Subtype.ext
            rcases f with ⟨b, rfl⟩
            cases b
            · rfl
            · exact svStep_negate_self
          right_inv := fun y ↦ by
            apply Subtype.ext
            rcases f with ⟨b, rfl⟩
            cases b
            · rfl
            · simpa [IsoRoot.negate_negate] using
                svStep_negate_self (r := r.negate) (lam := y.1) } }
  map_id r := by
    apply symmHom_ext
    intro x
    apply Subtype.ext
    rw [symmHomApply_id, symmHomApply_mk, Equiv.coe_fn_mk]
    rfl
  map_comp {r s t} f g := by
    apply symmHom_ext
    intro x
    apply Subtype.ext
    rw [symmHomApply_comp]
    rcases f with ⟨b₁, rfl⟩
    rcases g with ⟨b₂, rfl⟩
    cases b₁ <;> cases b₂
    · simp only [symmHomApply_mk, Equiv.coe_fn_mk]; rfl
    · simp only [symmHomApply_mk, Equiv.coe_fn_mk]; rfl
    · simp only [symmHomApply_mk, Equiv.coe_fn_mk]; rfl
    · simp only [symmHomApply_mk, Equiv.coe_fn_mk]
      change (if (true ^^ true) = true then svStep r x.1 else x.1) =
        svStep r.negate (svStep r x.1)
      simp [svStep_negate_self]

theorem svAction_map_apply {n m : ℕ} {r s : IsoRoot n m} (f : r ⟶ s)
    (u : ↑((svAction n m).obj r).carrier) :
    (symmHomApply ((svAction n m).map f) u).1 = if f.1 then svStep r u.1 else u.1 := by
  rw [symmHomApply_def]
  rfl

theorem svAction_map_true_val {n m : ℕ} (r : IsoRoot n m)
    (u : ↑((svAction n m).obj r).carrier) :
    (symmHomApply ((svAction n m).map (⟨true, rfl⟩ : r ⟶ r.negate)) u).1 = svStep r u.1 :=
  svAction_map_apply ⟨true, rfl⟩ u

theorem svRootVec_eq_svScaledRootVec {n m : ℕ} (r : IsoRoot n m) :
    svRootVec r = svScaledRootVec (𝕜 := ℤ) (m : ℤ) (n : ℤ) r := by
  rw [svScaledRootVec_def]
  ext k <;> simp [svRootVec, Pi.single_apply]

theorem svHyperplane_eq_svScaledHyperplane (n m : ℕ) (r : IsoRoot n m) :
    svHyperplane n m r = svScaledHyperplane ℤ n m (m : ℤ) (n : ℤ) r := by
  rw [svScaledHyperplane_def]
  rfl

theorem svStep_eq_svScaledStep {n m : ℕ} (r : IsoRoot n m) (lam : SuperVec ℤ n m) :
    svStep r lam = svScaledStep (𝕜 := ℤ) (m : ℤ) (n : ℤ) r lam := by
  rw [svScaledStep_def, ← svRootVec_eq_svScaledRootVec]
  rfl

private theorem symmHomApply_eqToHom_val {𝕏 : Type*} {A B : SymmGroupoidObj 𝕏}
    (h : A = B) (x : ↥A.carrier) :
    (symmHomApply (eqToHom h) x).1 = x.1 := by
  subst h
  rw [eqToHom_refl, symmHomApply_id]

theorem svAction_eq_svScaledAction (n m : ℕ) :
    svAction n m = svScaledAction ℤ n m (m : ℤ) (n : ℤ) := by
  refine CategoryTheory.Functor.ext
    (fun r ↦ SymmGroupoidObj.ext (by
      rw [svScaledAction_obj]
      exact svHyperplane_eq_svScaledHyperplane n m r)) ?_
  intro r s f
  apply symmHom_ext
  intro x
  apply Subtype.ext
  simp only [symmHomApply_comp, symmHomApply_eqToHom_val, svScaledAction_map_apply,
    svAction_map_apply, svStep_eq_svScaledStep]

/-- Full Weyl groupoid action of
$\mathfrak{W} = W \amalg (W \ltimes \mathfrak{T}_{\mathrm{iso}})$ on $\mathbb{Z}^{n|m}$ at
scaled parameters $(p, q) = (m, n)$. -/
def svWeylActionℤ (n m : ℕ) : SymmGroupoidAction (WeylGroupoidObj n m) (SuperVec ℤ n m) :=
  svScaledWeylAction ℤ n m (m : ℤ) (n : ℤ)

theorem svWeylActionℤ_def (n m : ℕ) :
    svWeylActionℤ n m = svScaledWeylAction ℤ n m (m : ℤ) (n : ℤ) := rfl

end SergeevVeselovFunctor

section RotationOperators

/-- Row-rotation operator $\nu$ on `SuperVec ℤ n m` (for $0 < n$), acting by
$\nu(a_1, \dots, a_n \mid b_1, \dots, b_m) =
(a_{\nu(1)}, \dots, a_{\nu(n)} \mid b_1, \dots, b_m)$. -/
def nuVecPerm {n m : ℕ} (hn : 0 < n) : Equiv.Perm (SuperVec ℤ n m) where
  toFun lam := (fun i ↦ lam.1 (nuIdx hn i), lam.2)
  invFun lam := (fun i ↦ lam.1 (nuIdxInv hn i), lam.2)
  left_inv lam := by
    ext i <;> simp
  right_inv lam := by
    ext i <;> simp

/-- Column-rotation operator $\eta$ on `SuperVec ℤ n m` (for $0 < m$), acting by
$\eta(a_1, \dots, a_n \mid b_1, \dots, b_m) =
(a_1, \dots, a_n \mid b_{\eta(1)}, \dots, b_{\eta(m)})$. -/
def etaVecPerm {n m : ℕ} (hm : 0 < m) : Equiv.Perm (SuperVec ℤ n m) where
  toFun lam := (lam.1, fun j ↦ lam.2 (etaIdx hm j))
  invFun lam := (lam.1, fun j ↦ lam.2 (etaIdxInv hm j))
  left_inv lam := by
    ext i <;> simp
  right_inv lam := by
    ext i <;> simp

/-- Combined rotation $\eta^i \nu^j \Lambda$ on `SuperVec ℤ n m` (for $0 < n$ and $0 < m$). -/
def rotVec {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (i j : ℤ) (lam : SuperVec ℤ n m) : SuperVec ℤ n m :=
  ((etaVecPerm (n := n) hm ^ i) * (nuVecPerm (m := m) hn ^ j)) lam

theorem nuVecPerm_superForm_root {n m : ℕ} (hn : 0 < n) (lam : SuperVec ℤ n m)
    (r : IsoRoot n m) :
    superForm (nuVecPerm hn lam) (rootVec ℤ (nuRootPerm hn r).row (nuRootPerm hn r).col) =
      superForm lam (rootVec ℤ r.row r.col) := by
  simp only [superForm_root_eq, nuVecPerm, nuRootPerm_def, Equiv.coe_fn_mk, nuIdx_nuIdxInv]

theorem etaVecPerm_superForm_root {n m : ℕ} (hm : 0 < m) (lam : SuperVec ℤ n m)
    (r : IsoRoot n m) :
    superForm (etaVecPerm hm lam) (rootVec ℤ (etaRootPerm hm r).row (etaRootPerm hm r).col) =
      superForm lam (rootVec ℤ r.row r.col) := by
  simp only [superForm_root_eq, etaVecPerm, etaRootPerm_def, Equiv.coe_fn_mk, etaIdx_etaIdxInv]

theorem nuVecPerm_svStep {n m : ℕ} (hn : 0 < n) (r : IsoRoot n m) (lam : SuperVec ℤ n m) :
    nuVecPerm hn (svStep r lam) = svStep (nuRootPerm hn r) (nuVecPerm hn lam) := by
  rcases r with ⟨b, i, j⟩
  cases b <;> ext k <;> simp only [nuVecPerm, nuRootPerm_def, svStep, svRootVec, Bool.false_eq_true,
    ↓reduceIte, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Pi.add_apply,
    Pi.sub_apply, Equiv.coe_fn_mk]
  · by_cases h1 : nuIdx hn k = i
    · have h2 : k = nuIdxInv hn i := by rw [← h1, nuIdxInv_nuIdx]
      simp only [h2, nuIdx_nuIdxInv, ↓reduceIte]
    · have h2 : k ≠ nuIdxInv hn i := fun h ↦ h1 (by rw [h, nuIdx_nuIdxInv])
      simp only [h1, h2, ↓reduceIte]
  · rfl
  · by_cases h1 : nuIdx hn k = i
    · have h2 : k = nuIdxInv hn i := by rw [← h1, nuIdxInv_nuIdx]
      simp only [h2, nuIdx_nuIdxInv, ↓reduceIte]
    · have h2 : k ≠ nuIdxInv hn i := fun h ↦ h1 (by rw [h, nuIdx_nuIdxInv])
      simp only [h1, h2, ↓reduceIte]
  · rfl

theorem etaVecPerm_svStep {n m : ℕ} (hm : 0 < m) (r : IsoRoot n m) (lam : SuperVec ℤ n m) :
    etaVecPerm hm (svStep r lam) = svStep (etaRootPerm hm r) (etaVecPerm hm lam) := by
  rcases r with ⟨b, i, j⟩
  cases b <;> ext k <;> simp only [etaVecPerm, etaRootPerm_def, svStep, svRootVec,
    Bool.false_eq_true,
    ↓reduceIte, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Pi.add_apply,
    Pi.sub_apply, Equiv.coe_fn_mk]
  · rfl
  · by_cases h1 : etaIdx hm k = j
    · have h2 : k = etaIdxInv hm j := by rw [← h1, etaIdxInv_etaIdx]
      simp only [h2, etaIdx_etaIdxInv, ↓reduceIte]
    · have h2 : k ≠ etaIdxInv hm j := fun h ↦ h1 (by rw [h, etaIdx_etaIdxInv])
      simp only [h1, h2, ↓reduceIte]
  · rfl
  · by_cases h1 : etaIdx hm k = j
    · have h2 : k = etaIdxInv hm j := by rw [← h1, etaIdxInv_etaIdx]
      simp only [h2, etaIdx_etaIdxInv, ↓reduceIte]
    · have h2 : k ≠ etaIdxInv hm j := fun h ↦ h1 (by rw [h, etaIdx_etaIdxInv])
      simp only [h1, h2, ↓reduceIte]

theorem rotVec_superForm_root {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (i j : ℤ) (lam : SuperVec ℤ n m) (r : IsoRoot n m) :
    superForm (rotVec hn hm (-i) (-j) lam) (rootVec ℤ r.row r.col) =
      superForm lam (rootVec ℤ (rotRoot hn hm i j r).row (rotRoot hn hm i j r).col) := by
  have hnu : ∀ (k : ℤ) (v : SuperVec ℤ n m) (x : IsoRoot n m),
      superForm ((nuVecPerm hn ^ (-k)) v) (rootVec ℤ x.row x.col) =
        superForm v (rootVec ℤ ((nuRootPerm hn ^ k) x).row ((nuRootPerm hn ^ k) x).col) := by
    intro (k : ℤ)
    induction k using Int.induction_on with
    | zero => intro v x; simp
    | succ k ih =>
      intro v x
      rw [neg_add, zpow_add, zpow_neg_one, zpow_add, zpow_one, Equiv.Perm.mul_apply,
        Equiv.Perm.mul_apply, ih]
      have hinv := nuVecPerm_superForm_root hn ((nuVecPerm hn)⁻¹ v)
        ((nuRootPerm hn ^ (k : ℤ)) x)
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.coe_one, id_eq] at hinv
      have hcomm : (nuRootPerm (m := m) hn) ((nuRootPerm (m := m) hn ^ (k : ℤ)) x) =
          (nuRootPerm (m := m) hn ^ (k : ℤ)) (nuRootPerm (m := m) hn x) := by
        simpa [Equiv.Perm.mul_apply] using
          DFunLike.congr_fun (Commute.self_zpow (nuRootPerm (m := m) hn) (k : ℤ)) x
      rw [hcomm] at hinv
      exact hinv.symm
    | pred k ih =>
      intro v x
      have hneg : -(-(k : ℤ) - 1) = -(-(k : ℤ)) + 1 := by omega
      rw [hneg, sub_eq_add_neg, zpow_add, zpow_one, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply,
        Equiv.Perm.mul_apply, ih]
      have hinv := nuVecPerm_superForm_root hn v
        ((nuRootPerm hn)⁻¹ ((nuRootPerm hn ^ (-(k : ℤ))) x))
      have hperm : (nuRootPerm hn) ((nuRootPerm hn)⁻¹ ((nuRootPerm hn ^ (-(k : ℤ))) x)) =
          (nuRootPerm hn ^ (-(k : ℤ))) x := by
        rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.coe_one, id_eq]
      rw [hperm] at hinv
      have hcomm : (nuRootPerm (m := m) hn)⁻¹ ((nuRootPerm (m := m) hn ^ (-(k : ℤ))) x) =
          (nuRootPerm (m := m) hn ^ (-(k : ℤ))) ((nuRootPerm (m := m) hn)⁻¹ x) := by
        simpa [Equiv.Perm.mul_apply] using DFunLike.congr_fun
          (Commute.self_zpow (nuRootPerm (m := m) hn) (-(k : ℤ))).inv_left x
      rw [hcomm] at hinv
      exact hinv
  have heta : ∀ (k : ℤ) (v : SuperVec ℤ n m) (x : IsoRoot n m),
      superForm ((etaVecPerm hm ^ (-k)) v) (rootVec ℤ x.row x.col) =
        superForm v (rootVec ℤ ((etaRootPerm hm ^ k) x).row ((etaRootPerm hm ^ k) x).col) := by
    intro (k : ℤ)
    induction k using Int.induction_on with
    | zero => intro v x; simp
    | succ k ih =>
      intro v x
      rw [neg_add, zpow_add, zpow_neg_one, zpow_add, zpow_one, Equiv.Perm.mul_apply,
        Equiv.Perm.mul_apply, ih]
      have hinv := etaVecPerm_superForm_root hm ((etaVecPerm hm)⁻¹ v)
        ((etaRootPerm hm ^ (k : ℤ)) x)
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.coe_one, id_eq] at hinv
      have hcomm : (etaRootPerm (n := n) hm) ((etaRootPerm (n := n) hm ^ (k : ℤ)) x) =
          (etaRootPerm (n := n) hm ^ (k : ℤ)) (etaRootPerm (n := n) hm x) := by
        simpa [Equiv.Perm.mul_apply] using
          DFunLike.congr_fun (Commute.self_zpow (etaRootPerm (n := n) hm) (k : ℤ)) x
      rw [hcomm] at hinv
      exact hinv.symm
    | pred k ih =>
      intro v x
      have hneg : -(-(k : ℤ) - 1) = -(-(k : ℤ)) + 1 := by omega
      rw [hneg, sub_eq_add_neg, zpow_add, zpow_one, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply,
        Equiv.Perm.mul_apply, ih]
      have hinv := etaVecPerm_superForm_root hm v
        ((etaRootPerm hm)⁻¹ ((etaRootPerm hm ^ (-(k : ℤ))) x))
      have hperm : (etaRootPerm hm) ((etaRootPerm hm)⁻¹ ((etaRootPerm hm ^ (-(k : ℤ))) x)) =
          (etaRootPerm hm ^ (-(k : ℤ))) x := by
        rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.coe_one, id_eq]
      rw [hperm] at hinv
      have hcomm : (etaRootPerm (n := n) hm)⁻¹ ((etaRootPerm (n := n) hm ^ (-(k : ℤ))) x) =
          (etaRootPerm (n := n) hm ^ (-(k : ℤ))) ((etaRootPerm (n := n) hm)⁻¹ x) := by
        simpa [Equiv.Perm.mul_apply] using DFunLike.congr_fun
          (Commute.self_zpow (etaRootPerm (n := n) hm) (-(k : ℤ))).inv_left x
      rw [hcomm] at hinv
      exact hinv
  have hcomm : (nuRootPerm (m := m) hn ^ j) ((etaRootPerm (n := n) hm ^ i) r) =
      (etaRootPerm (n := n) hm ^ i) ((nuRootPerm (m := m) hn ^ j) r) := by
    have hc : Commute (etaRootPerm (n := n) hm ^ i) (nuRootPerm (m := m) hn ^ j) :=
      Commute.zpow_zpow (by ext x <;> rfl) i j
    simpa [Equiv.Perm.mul_apply] using DFunLike.congr_fun hc.symm r
  simp only [rotVec, rotRoot_def]
  rw [Equiv.Perm.mul_apply, heta, hnu, hcomm]

/-- Hyperplane equivariance under rotation: for $0 < n$, $0 < m$, $\beta = \eta^i \nu^j \alpha$,
and $\Lambda \in \Pi_{\pm\beta}$, one has $\eta^{-i} \nu^{-j} \Lambda \in \Pi_{\pm\alpha}$. -/
theorem rotVec_neg_mem_svHyperplane {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {i j : ℤ} {r : IsoRoot n m} {lam : SuperVec ℤ n m}
    (h : lam ∈ svHyperplane n m (rotRoot hn hm i j r)) :
    rotVec hn hm (-i) (-j) lam ∈ svHyperplane n m r := by
  simp only [svHyperplane, Set.mem_ofPred_eq, rotRoot_isPos] at h ⊢
  rw [rotVec_superForm_root hn hm i j lam r]
  exact h

/-- Commutation of reflection steps with rotation (for $0 < n$, $0 < m$, and
$\beta = \eta^i \nu^j \alpha$):
$\tau_{\pm\alpha}(\eta^{-i} \nu^{-j} \Lambda) =
\eta^{-i} \nu^{-j} \tau_{\pm\beta}(\Lambda)$. -/
theorem svStep_rotVec_neg {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (i j : ℤ) (r : IsoRoot n m) (lam : SuperVec ℤ n m) :
    svStep r (rotVec hn hm (-i) (-j) lam) =
      rotVec hn hm (-i) (-j) (svStep (rotRoot hn hm i j r) lam) := by
  have hnu_inv : ∀ (v : SuperVec ℤ n m) (x : IsoRoot n m),
      svStep x ((nuVecPerm hn)⁻¹ v) = (nuVecPerm hn)⁻¹ (svStep (nuRootPerm hn x) v) := by
    intro v x
    apply (nuVecPerm hn).injective
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.coe_one, id_eq,
      nuVecPerm_svStep, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.coe_one, id_eq]
  have hnu_pos : ∀ (v : SuperVec ℤ n m) (x : IsoRoot n m),
      svStep x ((nuVecPerm hn) v) = (nuVecPerm hn) (svStep ((nuRootPerm hn)⁻¹ x) v) := by
    intro v x
    have h1 := nuVecPerm_svStep hn ((nuRootPerm hn)⁻¹ x) v
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.coe_one, id_eq] at h1
    exact h1.symm
  have hnu : ∀ (k : ℤ) (v : SuperVec ℤ n m) (x : IsoRoot n m),
      svStep x ((nuVecPerm hn ^ (-k)) v) =
        (nuVecPerm hn ^ (-k)) (svStep ((nuRootPerm hn ^ k) x) v) := by
    intro (k : ℤ)
    induction k using Int.induction_on with
    | zero => intro v x; simp
    | succ k ih =>
      intro v x
      rw [neg_add, zpow_add, zpow_neg_one, zpow_add, zpow_one, Equiv.Perm.mul_apply,
        Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, hnu_inv]
      have hcomm : (nuRootPerm (m := m) hn) ((nuRootPerm (m := m) hn ^ (k : ℤ)) x) =
          (nuRootPerm (m := m) hn ^ (k : ℤ)) (nuRootPerm (m := m) hn x) := by
        simpa [Equiv.Perm.mul_apply] using
          DFunLike.congr_fun (Commute.self_zpow (nuRootPerm (m := m) hn) (k : ℤ)) x
      rw [hcomm]
    | pred k ih =>
      intro v x
      have hneg : -(-(k : ℤ) - 1) = -(-(k : ℤ)) + 1 := by omega
      rw [hneg, sub_eq_add_neg, zpow_add, zpow_one, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply,
        Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, hnu_pos]
      have hcomm : (nuRootPerm (m := m) hn)⁻¹ ((nuRootPerm (m := m) hn ^ (-(k : ℤ))) x) =
          (nuRootPerm (m := m) hn ^ (-(k : ℤ))) ((nuRootPerm (m := m) hn)⁻¹ x) := by
        simpa [Equiv.Perm.mul_apply] using DFunLike.congr_fun
          (Commute.self_zpow (nuRootPerm (m := m) hn) (-(k : ℤ))).inv_left x
      rw [hcomm]
  have heta_inv : ∀ (v : SuperVec ℤ n m) (x : IsoRoot n m),
      svStep x ((etaVecPerm hm)⁻¹ v) = (etaVecPerm hm)⁻¹ (svStep (etaRootPerm hm x) v) := by
    intro v x
    apply (etaVecPerm hm).injective
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.coe_one, id_eq,
      etaVecPerm_svStep, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.coe_one, id_eq]
  have heta_pos : ∀ (v : SuperVec ℤ n m) (x : IsoRoot n m),
      svStep x ((etaVecPerm hm) v) = (etaVecPerm hm) (svStep ((etaRootPerm hm)⁻¹ x) v) := by
    intro v x
    have h1 := etaVecPerm_svStep hm ((etaRootPerm hm)⁻¹ x) v
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.coe_one, id_eq] at h1
    exact h1.symm
  have heta : ∀ (k : ℤ) (v : SuperVec ℤ n m) (x : IsoRoot n m),
      svStep x ((etaVecPerm hm ^ (-k)) v) =
        (etaVecPerm hm ^ (-k)) (svStep ((etaRootPerm hm ^ k) x) v) := by
    intro (k : ℤ)
    induction k using Int.induction_on with
    | zero => intro v x; simp
    | succ k ih =>
      intro v x
      rw [neg_add, zpow_add, zpow_neg_one, zpow_add, zpow_one, Equiv.Perm.mul_apply,
        Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, heta_inv]
      have hcomm : (etaRootPerm (n := n) hm) ((etaRootPerm (n := n) hm ^ (k : ℤ)) x) =
          (etaRootPerm (n := n) hm ^ (k : ℤ)) (etaRootPerm (n := n) hm x) := by
        simpa [Equiv.Perm.mul_apply] using
          DFunLike.congr_fun (Commute.self_zpow (etaRootPerm (n := n) hm) (k : ℤ)) x
      rw [hcomm]
    | pred k ih =>
      intro v x
      have hneg : -(-(k : ℤ) - 1) = -(-(k : ℤ)) + 1 := by omega
      rw [hneg, sub_eq_add_neg, zpow_add, zpow_one, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply,
        Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, heta_pos]
      have hcomm : (etaRootPerm (n := n) hm)⁻¹ ((etaRootPerm (n := n) hm ^ (-(k : ℤ))) x) =
          (etaRootPerm (n := n) hm ^ (-(k : ℤ))) ((etaRootPerm (n := n) hm)⁻¹ x) := by
        simpa [Equiv.Perm.mul_apply] using DFunLike.congr_fun
          (Commute.self_zpow (etaRootPerm (n := n) hm) (-(k : ℤ))).inv_left x
      rw [hcomm]
  have hcomm : (nuRootPerm (m := m) hn ^ j) ((etaRootPerm (n := n) hm ^ i) r) =
      (etaRootPerm (n := n) hm ^ i) ((nuRootPerm (m := m) hn ^ j) r) := by
    have hc : Commute (etaRootPerm (n := n) hm ^ i) (nuRootPerm (m := m) hn ^ j) :=
      Commute.zpow_zpow (by ext x <;> rfl) i j
    simpa [Equiv.Perm.mul_apply] using DFunLike.congr_fun hc.symm r
  simp only [rotVec, rotRoot_def]
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, heta, hnu, hcomm]

end RotationOperators

section OrbitAndMatrix

/-- Base vector $\Lambda_0 = (m(n-1), \dots, m, 0 \mid 0, n, \dots, n(m-1))$ in
$\mathbb{Z}^{n|m}$. -/
def baseLambda0 (n m : ℕ) : SuperVec ℤ n m :=
  (fun i ↦ (m : ℤ) * ((n : ℤ) - 1 - (i.1 : ℤ)), fun j ↦ (n : ℤ) * (j.1 : ℤ))

/-- Shifted vector $\Lambda_0^{(k)} = \Lambda_0 + k \mathbf{m} \in \mathbb{Z}^{n|m}$. -/
def baseLambda0Shift (n m : ℕ) (k : ℤ) : SuperVec ℤ n m :=
  baseLambda0 n m + constSuperVec (k * (m : ℤ))

/-- The $\mathfrak{T}_{\mathrm{iso}}$-orbit $\mathbf{O}$ of $\Lambda_0$ under `svAction n m`. -/
def svOrbit (n m : ℕ) : Set (SuperVec ℤ n m) :=
  orbitSet (svAction n m) (baseLambda0 n m)

/-- Matrix $\mathbb{A}(\Lambda) \in \mathbb{k}^{n \times m}$ with $(i, j)$-entry
$(\Lambda, \varepsilon_i - \delta_j) = a_i - b_j$. -/
def svMat {𝕜 : Type*} [Ring 𝕜] {n m : ℕ} (lam : SuperVec 𝕜 n m) : Matrix (Fin n) (Fin m) 𝕜 :=
  Matrix.of fun i j ↦ superForm lam (rootVec 𝕜 i j)

@[simp]
theorem svMat_apply {𝕜 : Type*} [Ring 𝕜] {n m : ℕ} (lam : SuperVec 𝕜 n m)
    (i : Fin n) (j : Fin m) :
    svMat lam i j = lam.1 i - lam.2 j := by
  simp [svMat, superForm_root_eq]

/-- For $0 < n$ and $0 < m$, $\mathbb{A}(\Lambda) = \mathbb{A}(\Lambda')$ if and only if
$\Lambda = \Lambda' + \mathbf{a}$ for some $a \in \mathbb{k}$. -/
theorem svMat_eq_iff {𝕜 : Type*} [Ring 𝕜] {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (lam lam' : SuperVec 𝕜 n m) :
    svMat lam = svMat lam' ↔ ∃ a : 𝕜, lam = lam' + constSuperVec a := by
  constructor
  · intro h
    refine ⟨lam.1 ⟨0, hn⟩ - lam'.1 ⟨0, hn⟩, ?_⟩
    have h00 := congrFun (congrFun h ⟨0, hn⟩) ⟨0, hm⟩
    simp only [svMat_apply] at h00
    ext i
    · have hi0 := congrFun (congrFun h i) ⟨0, hm⟩
      simp only [svMat_apply] at hi0
      simp only [Prod.fst_add, Pi.add_apply, constSuperVec_def]
      have h1 : lam.1 i - lam.1 ⟨0, hn⟩ = lam'.1 i - lam'.1 ⟨0, hn⟩ := by
        rw [← add_sub_add_right_eq_sub (lam.1 i) (lam.1 ⟨0, hn⟩) (lam'.2 ⟨0, hm⟩),
          ← add_sub_add_right_eq_sub (lam'.1 i) (lam'.1 ⟨0, hn⟩) (lam.2 ⟨0, hm⟩),
          sub_eq_sub_iff_add_eq_add.mp hi0, sub_eq_sub_iff_add_eq_add.mp h00]
      rw [← sub_add_cancel (lam.1 i) (lam.1 ⟨0, hn⟩), h1]
      abel
    · have h0j := congrFun (congrFun h ⟨0, hn⟩) i
      simp only [svMat_apply] at h0j
      simp only [Prod.snd_add, Pi.add_apply, constSuperVec_def]
      calc
        lam.2 i = lam.1 ⟨0, hn⟩ - (lam.1 ⟨0, hn⟩ - lam.2 i) := (sub_sub_cancel _ _).symm
        _ = lam.1 ⟨0, hn⟩ - (lam'.1 ⟨0, hn⟩ - lam'.2 i) := by rw [h0j]
        _ = lam'.2 i + (lam.1 ⟨0, hn⟩ - lam'.1 ⟨0, hn⟩) := by abel
  · rintro ⟨a, rfl⟩
    ext i j
    simp only [svMat_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply, constSuperVec_def]
    abel

/-- If the left entries of $\Lambda \in \mathbb{Z}^{n|m}$ form a complete set of residues
modulo $n$ and its right entries form a complete set of residues modulo $m$, then the same holds
throughout the $\mathfrak{T}_{\mathrm{iso}}$-orbit of $\Lambda$ under `svAction n m`. -/
theorem completeResidues_svOrbit {n m : ℕ}
    {lam lam' : SuperVec ℤ n m}
    (heps : Function.Bijective (fun i : Fin n ↦ (lam.1 i : ZMod n)))
    (hdelta : Function.Bijective (fun j : Fin m ↦ (lam.2 j : ZMod m)))
    (horb : lam' ∈ orbitSet (svAction n m) lam) :
    Function.Bijective (fun i : Fin n ↦ (lam'.1 i : ZMod n)) ∧
      Function.Bijective (fun j : Fin m ↦ (lam'.2 j : ZMod m)) := by
  have hstep : ∀ {r s : IsoRoot n m} (f : r ⟶ s) (u : ↥((svAction n m).obj r).carrier),
      (fun i : Fin n ↦ ((symmHomApply ((svAction n m).map f) u).1.1 i : ZMod n)) =
        (fun i : Fin n ↦ (u.1.1 i : ZMod n)) ∧
      (fun j : Fin m ↦ ((symmHomApply ((svAction n m).map f) u).1.2 j : ZMod m)) =
        (fun j : Fin m ↦ (u.1.2 j : ZMod m)) := by
    intro r s f u
    simp only [svAction_map_apply]
    rcases f with ⟨b, rfl⟩
    cases b
    · simp
    · rcases r with ⟨isPos, r₀, c₀⟩
      cases isPos <;> refine ⟨funext fun i ↦ ?_, funext fun j ↦ ?_⟩
      · by_cases hi : i = r₀ <;> simp [svStep, svRootVec, hi]
      · by_cases hj : j = c₀ <;> simp [svStep, svRootVec, hj]
      · by_cases hi : i = r₀ <;> simp [svStep, svRootVec, hi]
      · by_cases hj : j = c₀ <;> simp [svStep, svRootVec, hj]
  rw [mem_orbitSet_iff, orbitRel_def] at horb
  induction horb with
  | refl => exact ⟨heps, hdelta⟩
  | tail _ hadj ih =>
    obtain ⟨heps_u, hdelta_u⟩ := ih
    rw [cayleyDigraph_adj] at hadj
    rcases hadj with ⟨r, s, f, hu, huv⟩
    obtain ⟨heps_eq, hdelta_eq⟩ := hstep f ⟨_, hu⟩
    rw [← huv, heps_eq, hdelta_eq]
    exact ⟨heps_u, hdelta_u⟩

/-- If the left entries of $\Lambda \in \mathbb{Z}^{n|m}$ form a complete set of residues
modulo $n$ and its right entries form a complete set of residues modulo $m$, then the same holds
throughout the entire $\mathfrak{W}$-orbit of $\Lambda$ under `svWeylActionℤ n m`. -/
theorem completeResidues_svWeylOrbit {n m : ℕ}
    {lam lam' : SuperVec ℤ n m}
    (heps : Function.Bijective (fun i : Fin n ↦ (lam.1 i : ZMod n)))
    (hdelta : Function.Bijective (fun j : Fin m ↦ (lam.2 j : ZMod m)))
    (horb : lam' ∈ orbitSet (svWeylActionℤ n m) lam) :
    Function.Bijective (fun i : Fin n ↦ (lam'.1 i : ZMod n)) ∧
      Function.Bijective (fun j : Fin m ↦ (lam'.2 j : ZMod m)) := by
  rw [svWeylActionℤ_def, orbitSet_svScaledWeylAction, Set.mem_iUnion] at horb
  rcases horb with ⟨w, u, hu, rfl⟩
  rw [← svAction_eq_svScaledAction] at hu
  obtain ⟨hu_eps, hu_delta⟩ := completeResidues_svOrbit heps hdelta hu
  refine ⟨?_, ?_⟩
  · have hcomp : (fun i : Fin n ↦ ((weylActVec w u).1 i : ZMod n)) =
        (fun i : Fin n ↦ (u.1 i : ZMod n)) ∘ w.1.symm := by
      ext i
      simp [weylActVec_fst]
    rw [hcomp]
    exact hu_eps.comp w.1.symm.bijective
  · have hcomp : (fun j : Fin m ↦ ((weylActVec w u).2 j : ZMod m)) =
        (fun j : Fin m ↦ (u.2 j : ZMod m)) ∘ w.2.symm := by
      ext j
      simp [weylActVec_snd]
    rw [hcomp]
    exact hu_delta.comp w.2.symm.bijective

/-- When $0 < n$, $0 < m$, and $\gcd(n, m) = 1$, for any $\Lambda \in \mathbf{O}$, the matrix
$\mathbb{A}(\Lambda)$ has at most one zero entry in each row and in each column. -/
theorem svMat_at_most_one_zero {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hcop : Nat.Coprime n m) {lam : SuperVec ℤ n m} (horb : lam ∈ svOrbit n m) :
    (∀ (i : Fin n) (j₁ j₂ : Fin m), svMat lam i j₁ = 0 → svMat lam i j₂ = 0 → j₁ = j₂) ∧
      (∀ (j : Fin m) (i₁ i₂ : Fin n), svMat lam i₁ j = 0 → svMat lam i₂ j = 0 → i₁ = i₂) := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have heps0 : Function.Bijective (fun i : Fin n ↦ ((baseLambda0 n m).1 i : ZMod n)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun i₁ i₂ h ↦ ?_, by simp⟩
    simp only [baseLambda0, Int.cast_mul, Int.cast_natCast, Int.cast_sub, Int.cast_one] at h
    have hsub : ((m : ZMod n) * ((n : ZMod n) - 1 - (i₁.1 : ZMod n))) -
        ((m : ZMod n) * ((n : ZMod n) - 1 - (i₂.1 : ZMod n))) = 0 := sub_eq_zero.mpr h
    have hfac : (m : ZMod n) * ((i₂.1 : ZMod n) - (i₁.1 : ZMod n)) = 0 := by
      calc
        (m : ZMod n) * ((i₂.1 : ZMod n) - (i₁.1 : ZMod n))
          = (m : ZMod n) * ((n : ZMod n) - 1 - (i₁.1 : ZMod n)) -
              (m : ZMod n) * ((n : ZMod n) - 1 - (i₂.1 : ZMod n)) := by ring
        _ = 0 := hsub
    have hunit : IsUnit (m : ZMod n) := (ZMod.isUnit_iff_coprime m n).mpr hcop.symm
    have hdiff : (i₂.1 : ZMod n) - (i₁.1 : ZMod n) = 0 := hunit.mul_right_eq_zero.mp hfac
    have heq_zmod : (i₁.1 : ZMod n) = (i₂.1 : ZMod n) := (sub_eq_zero.mp hdiff).symm
    have hnat : i₁.1 % n = i₂.1 % n := by
      simpa [ZMod.natCast_eq_natCast_iff'] using heq_zmod
    rw [Nat.mod_eq_of_lt i₁.2, Nat.mod_eq_of_lt i₂.2] at hnat
    exact Fin.ext hnat
  have hdelta0 : Function.Bijective (fun j : Fin m ↦ ((baseLambda0 n m).2 j : ZMod m)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun j₁ j₂ h ↦ ?_, by simp⟩
    simp only [baseLambda0, Int.cast_mul, Int.cast_natCast] at h
    have hsub : (n : ZMod m) * ((j₁.1 : ZMod m) - (j₂.1 : ZMod m)) = 0 := by
      calc
        (n : ZMod m) * ((j₁.1 : ZMod m) - (j₂.1 : ZMod m))
          = (n : ZMod m) * (j₁.1 : ZMod m) - (n : ZMod m) * (j₂.1 : ZMod m) := by ring
        _ = 0 := sub_eq_zero.mpr h
    have hunit : IsUnit (n : ZMod m) := (ZMod.isUnit_iff_coprime n m).mpr hcop
    have hdiff : (j₁.1 : ZMod m) - (j₂.1 : ZMod m) = 0 := hunit.mul_right_eq_zero.mp hsub
    have heq_zmod : (j₁.1 : ZMod m) = (j₂.1 : ZMod m) := sub_eq_zero.mp hdiff
    have hnat : j₁.1 % m = j₂.1 % m := by
      simpa [ZMod.natCast_eq_natCast_iff'] using heq_zmod
    rw [Nat.mod_eq_of_lt j₁.2, Nat.mod_eq_of_lt j₂.2] at hnat
    exact Fin.ext hnat
  obtain ⟨heps, hdelta⟩ := completeResidues_svOrbit heps0 hdelta0 horb
  refine ⟨fun i j₁ j₂ h1 h2 ↦ ?_, fun j i₁ i₂ h1 h2 ↦ ?_⟩
  · simp only [svMat_apply] at h1 h2
    have hval : lam.2 j₁ = lam.2 j₂ := by linarith
    exact hdelta.injective (congrArg Int.cast hval)
  · simp only [svMat_apply] at h1 h2
    have hval : lam.1 i₁ = lam.1 i₂ := by linarith
    exact heps.injective (congrArg Int.cast hval)

end OrbitAndMatrix

section PartitionToSuperVec

/-- The map $x : X \to \mathbb{Z}^{n|m}$ defined on a partition $\lambda$ by coordinates
$a_i = m(n - i) + n \lambda_{n+1-i}$ and $b_j = n(j - 1) + m \lambda'_j$. -/
def partToSuperVec {n m : ℕ} (lam : RectPartition n m) : SuperVec ℤ n m :=
  (fun i ↦ (m : ℤ) * ((n : ℤ) - 1 - (i.1 : ℤ)) + (n : ℤ) * (lam.parts i.rev : ℤ),
   fun j ↦ (n : ℤ) * (j.1 : ℤ) + (m : ℤ) * ((RectPartition.conjPart lam).parts j : ℤ))

@[simp]
theorem partToSuperVec_empty (n m : ℕ) :
    partToSuperVec (RectPartition.empty n m) = baseLambda0 n m := by
  ext i
  · simp only [partToSuperVec, baseLambda0]
    simp only [RectPartition.empty_def]
    simp
  · simp only [partToSuperVec, baseLambda0, RectPartition.conjPart_empty]
    simp only [RectPartition.empty_def]
    simp

theorem partToSuperVec_full (n m : ℕ) :
    partToSuperVec (RectPartition.full n m) =
      baseLambda0 n m + constSuperVec ((m : ℤ) * (n : ℤ)) := by
  ext i
  · simp only [partToSuperVec, baseLambda0, constSuperVec_def, Prod.fst_add, Pi.add_apply]
    simp only [RectPartition.full_def]
    ring
  · simp only [partToSuperVec, baseLambda0, constSuperVec_def, Prod.snd_add, Pi.add_apply,
      RectPartition.conjPart_full]
    simp only [RectPartition.full_def]

/-- Difference formula for the left coordinates of $x(\lambda)$:
$a_i - a_k = m(k - i) + n(\lambda_{n+1-i} - \lambda_{n+1-k})$. -/
theorem partToSuperVec_eps_sub {n m : ℕ} (lam : RectPartition n m) (i k : Fin n) :
    (partToSuperVec lam).1 i - (partToSuperVec lam).1 k =
      (m : ℤ) * ((k.1 : ℤ) - (i.1 : ℤ)) +
        (n : ℤ) * ((lam.parts i.rev : ℤ) - (lam.parts k.rev : ℤ)) := by
  simp only [partToSuperVec]
  ring

/-- Difference formula for the right coordinates of $x(\lambda)$:
$b_j - b_k = n(j - k) + m(\lambda'_j - \lambda'_k)$. -/
theorem partToSuperVec_delta_sub {n m : ℕ} (lam : RectPartition n m) (j k : Fin m) :
    (partToSuperVec lam).2 j - (partToSuperVec lam).2 k =
      (n : ℤ) * ((j.1 : ℤ) - (k.1 : ℤ)) +
        (m : ℤ) * (((RectPartition.conjPart lam).parts j : ℤ) -
          ((RectPartition.conjPart lam).parts k : ℤ)) := by
  simp only [partToSuperVec]
  ring

/-- If $(i, j)$ is an outer corner of $\lambda$ ($\lambda \in X_{\varepsilon_i - \delta_j}$),
then $x(\lambda) \in \Pi_{\varepsilon_i - \delta_j}$. -/
theorem partToSuperVec_mem_svHyperplane_of_outer {n m : ℕ} {lam : RectPartition n m}
    {i : Fin n} {j : Fin m} (h : lam.IsOuterCorner i j) :
    partToSuperVec lam ∈ svHyperplane n m (IsoRoot.pos i j) := by
  simp only [svHyperplane, IsoRoot.pos_def, ↓reduceIte, Set.mem_ofPred_eq, superForm_root_eq,
    partToSuperVec]
  have h1 : (lam.parts i.rev : ℤ) = (j.1 : ℤ) := congrArg Nat.cast h.1
  have hcol := h.2
  have hi := i.2
  have h2 : ((RectPartition.conjPart lam).parts j : ℤ) = (n : ℤ) - 1 - (i.1 : ℤ) := by omega
  rw [h1, h2]
  ring

/-- If $(i, j)$ is an inner corner of $\lambda$
($\lambda \in X_{-(\varepsilon_i - \delta_j)}$), then
$x(\lambda) \in \Pi_{-(\varepsilon_i - \delta_j)}$. -/
theorem partToSuperVec_mem_svHyperplane_of_inner {n m : ℕ} {lam : RectPartition n m}
    {i : Fin n} {j : Fin m} (h : lam.IsInnerCorner i j) :
    partToSuperVec lam ∈ svHyperplane n m (IsoRoot.neg i j) := by
  simp only [svHyperplane, IsoRoot.neg_def, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq,
    superForm_root_eq, partToSuperVec]
  have h1 : (lam.parts i.rev : ℤ) = (j.1 : ℤ) + 1 := by
    have := h.1
    omega
  have hcol := h.2
  have hi := i.2
  have h2 : ((RectPartition.conjPart lam).parts j : ℤ) = (n : ℤ) - (i.1 : ℤ) := by omega
  rw [h1, h2]
  ring

/-- Equivariance of $x$ under single-box steps: for $\lambda \in X_{\pm\alpha}$,
$x(t_{\pm\alpha}(\lambda)) = \tau_{\pm\alpha}(x(\lambda))$. -/
theorem partToSuperVec_cornerStep {n m : ℕ} {r : IsoRoot n m} {lam : RectPartition n m}
    (h : lam ∈ cornerDomain r) :
    partToSuperVec (cornerStep r lam) = svStep r (partToSuperVec lam) := by
  rcases r with ⟨b, i, j⟩
  cases b
  · simp only [cornerDomain_def, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq] at h
    simp only [cornerStep_def, svStep, svRootVec, Bool.false_eq_true, ↓reduceIte]
    ext k
    · simp only [partToSuperVec, Prod.fst_sub, Pi.sub_apply,
        RectPartition.removeCorner_parts_of_isInnerCorner h]
      by_cases hk : k = i
      · subst hk
        simp only [Function.update_self, ↓reduceIte]
        have hpos : 1 ≤ lam.parts k.rev := by have := h.1; omega
        rw [Nat.cast_sub hpos]
        push_cast
        ring
      · have hrev : k.rev ≠ i.rev := fun heq ↦ hk (Fin.rev_inj.mp heq)
        simp [hk, hrev]
    · simp only [partToSuperVec, Prod.snd_sub, Pi.sub_apply,
        RectPartition.conjPart_removeCorner_parts h]
      by_cases hk : k = j
      · subst hk
        simp only [Function.update_self, ↓reduceIte]
        have hpos : 1 ≤ (RectPartition.conjPart lam).parts k := by
          have := h.2; have hi := i.2; omega
        rw [Nat.cast_sub hpos]
        push_cast
        ring
      · simp [hk]
  · simp only [cornerDomain_def, ↓reduceIte, Set.mem_ofPred_eq] at h
    simp only [cornerStep_def, svStep, svRootVec, ↓reduceIte]
    ext k
    · simp only [partToSuperVec, Prod.fst_add, Pi.add_apply,
        RectPartition.addCorner_parts_of_isOuterCorner h]
      by_cases hk : k = i
      · subst hk
        simp only [Function.update_self, ↓reduceIte, Nat.cast_add, Nat.cast_one]
        ring
      · have hrev : k.rev ≠ i.rev := fun heq ↦ hk (Fin.rev_inj.mp heq)
        simp [hk, hrev]
    · simp only [partToSuperVec, Prod.snd_add, Pi.add_apply,
        RectPartition.conjPart_addCorner_parts h]
      by_cases hk : k = j
      · subst hk
        simp only [Function.update_self, ↓reduceIte, Nat.cast_add, Nat.cast_one]
        ring
      · simp [hk]

/-- Every non-empty partition in `RectPartition n m` admits an inner corner. -/
theorem exists_isInnerCorner_of_card_pos {n m : ℕ} (lam : RectPartition n m)
    (hcard : 0 < lam.card) :
    ∃ (i : Fin n) (j : Fin m), lam.IsInnerCorner i j := by
  have hex_row : ∃ k : Fin n, 0 < lam.parts k := by
    by_contra h0
    push Not at h0
    have hsum : lam.card = 0 :=
      Finset.sum_eq_zero (fun k _ ↦ Nat.eq_zero_of_le_zero (h0 k))
    omega
  let S := Finset.univ.filter (fun k : Fin n ↦ 0 < lam.parts k)
  have hS : S.Nonempty := by
    rcases hex_row with ⟨k, hk⟩
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
  let k_max := S.max' hS
  have hk_mem : k_max ∈ S := Finset.max'_mem S hS
  have hk_pos : 0 < lam.parts k_max := (Finset.mem_filter.mp hk_mem).2
  let i : Fin n := k_max.rev
  let j : Fin m := ⟨lam.parts k_max - 1, by
    have hle := lam.le_cols k_max
    omega⟩
  refine ⟨i, j, ?_, ?_⟩
  · simp only [i, j, Fin.rev_rev]
    omega
  · have hset : Finset.univ.filter (fun r : Fin n ↦ j.1 < lam.parts r) =
        Finset.univ.filter (fun r : Fin n ↦ r.1 ≤ k_max.1) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, j]
      constructor
      · intro hlt
        by_contra hgt
        push Not at hgt
        have hr_mem : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        have hle := Finset.le_max' S r hr_mem
        change r.1 ≤ k_max.1 at hle
        omega
      · intro hle
        have hanti := lam.antitone hle
        omega
    simp only [RectPartition.conjPart_def]
    rw [hset]
    have hcard_le : (Finset.univ.filter (fun r : Fin n ↦ r.1 ≤ k_max.1)).card = k_max.1 + 1 := by
      calc
        (Finset.univ.filter (fun r : Fin n ↦ r.1 ≤ k_max.1)).card
          = (Finset.range (k_max.1 + 1)).card := by
              refine Finset.card_bij (fun r _ ↦ r.1) ?_ ?_ ?_
              · intro r hr
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hr ⊢
                omega
              · intro _ _ _ _ h
                exact Fin.ext h
              · intro c hc
                rw [Finset.mem_range] at hc
                exact ⟨⟨c, lt_of_lt_of_le hc k_max.2⟩,
                  by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega, rfl⟩
        _ = k_max.1 + 1 := Finset.card_range _
    rw [hcard_le]
    simp only [i, Fin.val_rev]
    have hk2 := k_max.2
    omega

/-- Every partition $\lambda \subseteq \mathbf{R}$ maps into the Sergeev-Veselov orbit:
$x(\lambda) \in \mathbf{O}$. -/
theorem partToSuperVec_mem_svOrbit {n m : ℕ} (lam : RectPartition n m) :
    partToSuperVec lam ∈ svOrbit n m := by
  suffices h : ∀ (c : ℕ) (μ : RectPartition n m), μ.card = c →
      partToSuperVec μ ∈ svOrbit n m from
    h lam.card lam rfl
  intro c
  induction c with
  | zero =>
    intro μ hc
    have hemp : μ = RectPartition.empty n m := by
      ext k
      have h0 : μ.parts k = 0 := by
        have hsum : ∑ r : Fin n, μ.parts r = 0 := hc
        exact Finset.sum_eq_zero_iff.mp hsum k (Finset.mem_univ k)
      exact h0
    rw [hemp, partToSuperVec_empty]
    exact mem_orbitSet_self (svAction n m) (baseLambda0 n m)
  | succ c ih =>
    intro μ hc
    obtain ⟨i, j, hinner⟩ := exists_isInnerCorner_of_card_pos μ (by omega)
    let μ' := μ.removeCorner i j
    have hc' : μ'.card = c := by
      have h1 : μ'.card + 1 = μ.card := RectPartition.card_removeCorner hinner
      omega
    have horb' : partToSuperVec μ' ∈ svOrbit n m := ih μ' hc'
    have houter' : μ'.IsOuterCorner i j := RectPartition.removeCorner_isOuterCorner hinner
    have hmem_hyp : partToSuperVec μ' ∈ svHyperplane n m (IsoRoot.pos i j) :=
      partToSuperVec_mem_svHyperplane_of_outer houter'
    have hdom : μ' ∈ cornerDomain (IsoRoot.pos i j) := by
      simpa [cornerDomain_def, IsoRoot.pos_def] using houter'
    have hstep : partToSuperVec (μ'.addCorner i j) =
        svStep (IsoRoot.pos i j) (partToSuperVec μ') := by
      simpa [cornerStep_def, IsoRoot.pos_def] using
        partToSuperVec_cornerStep (r := IsoRoot.pos i j) hdom
    have hadd_eq : μ'.addCorner i j = μ := RectPartition.addCorner_removeCorner hinner
    rw [hadd_eq] at hstep
    rw [hstep]
    rw [svOrbit, mem_orbitSet_iff, orbitRel_def] at horb' ⊢
    exact Relation.ReflTransGen.tail horb' ((cayleyDigraph_adj _ _ _).mpr
      ⟨IsoRoot.pos i j, (IsoRoot.pos i j).negate, rhoMor (IsoRoot.pos i j), hmem_hyp,
        by rw [svAction_map_apply, rhoMor_val]; simp⟩)

/-- Adding a constant supervector $c \mathbf{1}$ preserves every root hyperplane $\Pi_r$. -/
theorem svHyperplane_add_const {n m : ℕ} (r : IsoRoot n m) (v : SuperVec ℤ n m) (c : ℤ) :
    v + constSuperVec c ∈ svHyperplane n m r ↔ v ∈ svHyperplane n m r := by
  simp only [svHyperplane, Set.mem_ofPred_eq, superForm_root_eq, Prod.fst_add, Prod.snd_add,
    Pi.add_apply, constSuperVec_def]
  have hsub : (v.1 r.row + c) - (v.2 r.col + c) = v.1 r.row - v.2 r.col := by ring
  rw [hsub]

/-- Each reflection $\tau_r$ commutes with translation by $c \mathbf{1}$. -/
theorem svStep_add_const {n m : ℕ} (r : IsoRoot n m) (v : SuperVec ℤ n m) (c : ℤ) :
    svStep r (v + constSuperVec c) = svStep r v + constSuperVec c := by
  rcases r with ⟨b₀, i₀, j₀⟩
  cases b₀ <;> ext idx <;> simp [svStep, svRootVec, constSuperVec_def] <;> ring

/-- If $v \in \mathbf{O}$ and $\Lambda_0 + c\mathbf{1} \in \mathbf{O}$, then
$v + c\mathbf{1} \in \mathbf{O}$. -/
theorem svOrbit_add_const {n m : ℕ} {v : SuperVec ℤ n m} {c : ℤ}
    (hv : v ∈ svOrbit n m) (hc : baseLambda0 n m + constSuperVec c ∈ svOrbit n m) :
    v + constSuperVec c ∈ svOrbit n m := by
  rw [svOrbit, mem_orbitSet_iff, orbitRel_def] at hv hc ⊢
  induction hv with
  | refl =>
    exact hc
  | @tail u₀ w₀ _ hadj ih =>
    rw [cayleyDigraph_adj] at hadj
    rcases hadj with ⟨r, s, f, ha_mem, hab⟩
    rw [svAction_map_apply] at hab
    rcases f with ⟨isPos, rfl⟩
    cases isPos
    · simp only [Bool.false_eq_true, ↓reduceIte] at hab
      rw [← hab]
      exact ih
    · simp only [↓reduceIte] at hab
      have ha : u₀ + constSuperVec c ∈ svHyperplane n m r :=
        (svHyperplane_add_const r u₀ c).mpr ha_mem
      have hb : w₀ + constSuperVec c = svStep r (u₀ + constSuperVec c) := by
        rw [← hab, svStep_add_const]
      exact Relation.ReflTransGen.tail ih ((cayleyDigraph_adj _ _ _).mpr
        ⟨r, r.negate, ⟨true, rfl⟩, ha, by rw [svAction_map_true_val]; exact hb.symm⟩)

/-- For every $k \in \mathbb{Z}$, the shifted base vector $\Lambda_0 + k m n \mathbf{1}$ lies in
the Sergeev-Veselov orbit $\mathbf{O}$. -/
theorem baseLambda0_add_mul_mn_mem_svOrbit (n m : ℕ) (k : ℤ) :
    baseLambda0 n m + constSuperVec (k * ((m : ℤ) * (n : ℤ))) ∈ svOrbit n m := by
  have h_pos1 : baseLambda0 n m + constSuperVec ((m : ℤ) * (n : ℤ)) ∈ svOrbit n m := by
    rw [← partToSuperVec_full]
    exact partToSuperVec_mem_svOrbit (RectPartition.full n m)
  have h_neg1 : baseLambda0 n m + constSuperVec (-((m : ℤ) * (n : ℤ))) ∈ svOrbit n m := by
    have hback : OrbitRel (svAction n m)
        (baseLambda0 n m + constSuperVec ((m : ℤ) * (n : ℤ))) (baseLambda0 n m) :=
      orbitRel_symm (svAction n m) ((mem_orbitSet_iff _ _ _).mp h_pos1)
    have hshift : ∀ {u w : SuperVec ℤ n m},
        OrbitRel (svAction n m) u w →
        OrbitRel (svAction n m)
          (u + constSuperVec (-((m : ℤ) * (n : ℤ))))
          (w + constSuperVec (-((m : ℤ) * (n : ℤ)))) := by
      intro u w huw
      rw [orbitRel_def] at huw ⊢
      induction huw with
      | refl =>
        exact Relation.ReflTransGen.refl
      | @tail u₀ w₀ _ hadj ih =>
        rw [cayleyDigraph_adj] at hadj
        rcases hadj with ⟨r, s, f, ha_mem, hab⟩
        rw [svAction_map_apply] at hab
        rcases f with ⟨isPos, rfl⟩
        cases isPos
        · simp only [Bool.false_eq_true, ↓reduceIte] at hab
          rw [← hab]
          exact ih
        · simp only [↓reduceIte] at hab
          have ha : u₀ + constSuperVec (-((m : ℤ) * (n : ℤ))) ∈ svHyperplane n m r :=
            (svHyperplane_add_const r u₀ _).mpr ha_mem
          have hb : w₀ + constSuperVec (-((m : ℤ) * (n : ℤ))) =
              svStep r (u₀ + constSuperVec (-((m : ℤ) * (n : ℤ)))) := by
            rw [← hab, svStep_add_const]
          exact Relation.ReflTransGen.tail ih ((cayleyDigraph_adj _ _ _).mpr
            ⟨r, r.negate, ⟨true, rfl⟩, ha, by rw [svAction_map_true_val]; exact hb.symm⟩)
    have hres := hshift hback
    have hstart : (baseLambda0 n m + constSuperVec ((m : ℤ) * (n : ℤ))) +
        constSuperVec (-((m : ℤ) * (n : ℤ))) = baseLambda0 n m := by
      ext idx <;> simp [constSuperVec_def]
    rw [hstart] at hres
    exact (mem_orbitSet_iff _ _ _).mpr hres
  have h_nat : ∀ (t : ℕ),
      baseLambda0 n m + constSuperVec ((t : ℤ) * ((m : ℤ) * (n : ℤ))) ∈ svOrbit n m := by
    intro t
    induction t with
    | zero =>
      have hz : baseLambda0 n m + constSuperVec (((0 : ℕ) : ℤ) * ((m : ℤ) * (n : ℤ))) =
          baseLambda0 n m := by
        ext idx <;> simp [constSuperVec_def]
      rw [hz]
      exact mem_orbitSet_self (svAction n m) (baseLambda0 n m)
    | succ t ih =>
      have hsplit : baseLambda0 n m +
          constSuperVec (((t + 1 : ℕ) : ℤ) * ((m : ℤ) * (n : ℤ))) =
          (baseLambda0 n m + constSuperVec ((t : ℤ) * ((m : ℤ) * (n : ℤ)))) +
            constSuperVec ((m : ℤ) * (n : ℤ)) := by
        ext idx <;> simp [constSuperVec_def] <;> ring
      rw [hsplit]
      exact svOrbit_add_const ih h_pos1
  have h_neg_nat : ∀ (t : ℕ),
      baseLambda0 n m + constSuperVec (-((t : ℤ) * ((m : ℤ) * (n : ℤ)))) ∈ svOrbit n m := by
    intro t
    induction t with
    | zero =>
      have hz : baseLambda0 n m + constSuperVec (-(((0 : ℕ) : ℤ) * ((m : ℤ) * (n : ℤ)))) =
          baseLambda0 n m := by
        ext idx <;> simp [constSuperVec_def]
      rw [hz]
      exact mem_orbitSet_self (svAction n m) (baseLambda0 n m)
    | succ t ih =>
      have hsplit : baseLambda0 n m +
          constSuperVec (-(((t + 1 : ℕ) : ℤ) * ((m : ℤ) * (n : ℤ)))) =
          (baseLambda0 n m + constSuperVec (-((t : ℤ) * ((m : ℤ) * (n : ℤ))))) +
            constSuperVec (-((m : ℤ) * (n : ℤ))) := by
        ext idx <;> simp [constSuperVec_def] <;> ring
      rw [hsplit]
      exact svOrbit_add_const ih h_neg1
  cases k with
  | ofNat t =>
    exact h_nat t
  | negSucc t =>
    have hneg : (Int.negSucc t) * ((m : ℤ) * (n : ℤ)) =
        -(((t + 1 : ℕ) : ℤ) * ((m : ℤ) * (n : ℤ))) := by
      simp [Int.negSucc_eq]
      ring
    rw [hneg]
    exact h_neg_nat (t + 1)

end PartitionToSuperVec

section DefinitionalApi

theorem svRootVec_def {n m : ℕ} (r : IsoRoot n m) :
    svRootVec r =
      (fun k ↦ if k = r.row then (n : ℤ) else 0, fun k ↦ if k = r.col then (m : ℤ) else 0) :=
  rfl

theorem svHyperplane_def (n m : ℕ) (r : IsoRoot n m) :
    svHyperplane n m r =
      { lam | superForm lam (rootVec ℤ r.row r.col) =
          if r.isPos then 0 else (n : ℤ) - (m : ℤ) } := rfl

theorem svStep_def {n m : ℕ} (r : IsoRoot n m) (lam : SuperVec ℤ n m) :
    svStep r lam = if r.isPos then lam + svRootVec r else lam - svRootVec r := rfl

theorem svAction_def (n m : ℕ) :
    svAction n m =
      { obj := fun r ↦ ⟨svHyperplane n m r⟩
        map := (svAction n m).map
        map_id := (svAction n m).map_id
        map_comp := (svAction n m).map_comp } := rfl

theorem nuVecPerm_def {n m : ℕ} (hn : 0 < n) (lam : SuperVec ℤ n m) :
    nuVecPerm hn lam = (fun i ↦ lam.1 (nuIdx hn i), lam.2) := rfl

theorem etaVecPerm_def {n m : ℕ} (hm : 0 < m) (lam : SuperVec ℤ n m) :
    etaVecPerm hm lam = (lam.1, fun j ↦ lam.2 (etaIdx hm j)) := rfl

theorem rotVec_def {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (i j : ℤ) (lam : SuperVec ℤ n m) :
    rotVec hn hm i j lam =
      ((etaVecPerm (n := n) hm ^ i) * (nuVecPerm (m := m) hn ^ j)) lam := rfl

theorem baseLambda0_def (n m : ℕ) :
    baseLambda0 n m =
      (fun i ↦ (m : ℤ) * ((n : ℤ) - 1 - (i.1 : ℤ)), fun j ↦ (n : ℤ) * (j.1 : ℤ)) := rfl

theorem partToSuperVec_def {n m : ℕ} (lam : RectPartition n m) :
    partToSuperVec lam =
      (fun i ↦ (m : ℤ) * ((n : ℤ) - 1 - (i.1 : ℤ)) + (n : ℤ) * (lam.parts i.rev : ℤ),
       fun j ↦ (n : ℤ) * (j.1 : ℤ) + (m : ℤ) * ((RectPartition.conjPart lam).parts j : ℤ)) :=
  rfl

end DefinitionalApi

end Papers.arxiv_2412_16259
