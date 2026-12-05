module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir S. Gerdjikov, Georgi G. Grahovski,
   "On affine Toda field theories related to ${\bf D}_r$ algebras and their real Hamiltonian
   forms", arXiv:2401.18027 (v1), https://arxiv.org/abs/2401.18027, DOI:
   https://doi.org/10.1088/1742-6596/2719/1/012004. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_18027.Complexification

/-!
# $\mathbb{Z}_2$ External Automorphism Reductions: $\mathbf{D}_{r+1}^{(1)} \to \mathbf{B}_r^{(1)}$

Formalizes Sections 4.1 and 4.2 (lines 446–672 of `main.tex`):
the $\mathbb{Z}_2$ external automorphism $\mathcal{C}^\#$ of $\mathbf{D}_{r+1}^{(1)}$ swapping
$\alpha_r \leftrightarrow \alpha_{r+1}$ (`\eqref{eq:ex4}`, `\eqref{eq:E4.2}`), its eigenspace
decomposition $\mathbb{E}^{r+1} = \mathbb{E}_+ \oplus \mathbb{E}_-$ (`\eqref{eq:p-pm4}`), the
averaged roots $\beta_0, \dots, \beta_r$ of $\mathbf{B}_r^{(1)}$ (`\eqref{eq:bet-4}`) and
anti-averaged vector $\gamma_r = -e_{r+1}$ (`\eqref{eq:gam-4}`), the exact reduced RHF
Hamiltonian density and symplectic form (`\eqref{eq:H4H}`, `\eqref{eq:H4om}`), the restriction
to $\mathbb{E}_+$ yielding $\mathcal{H}_{\mathbf{B}_r^{(1)}}$ (`\eqref{eq:Ham-Br}`), the $r = 3$
specialization $\mathbf{D}_4^{(1)} \to \mathbf{B}_3^{(1)}$ (`\eqref{eq:E4.2a}`–
`\eqref{eq:Ham-B3}`), and counterexamples documenting the coordinate misprints in
`\eqref{eq:E4.2a}` and `\eqref{eq:H4H}`/`\eqref{eq:H2H}`.

## Main declarations

- `Papers.arxiv_2401_18027.dExternalInvolution`: $\mathbb{Z}_2$ reflection $\mathcal{C}^\#$
  on $\mathbb{E}^{r+1}$ sending $e_{r+1} \mapsto -e_{r+1}$ and fixing $e_1, \dots, e_r$.
- `Papers.arxiv_2401_18027.dExternalInvolution_dAffineRoot_perm`: $\mathcal{C}^\#$ swaps
  $\alpha_r \leftrightarrow \alpha_{r+1}$ and fixes $\alpha_0, \dots, \alpha_{r-1}$.
- `Papers.arxiv_2401_18027.rhfAvgRoot_dAffineRoot_le`,
  `Papers.arxiv_2401_18027.rhfAvgRoot_dAffineRoot_penultimate`: the averaged roots
  $\beta_k = \frac{1}{2}(\alpha_k + \mathcal{C}^\#(\alpha_k))$ coincide with the admissible
  roots of $\mathbf{B}_r^{(1)}$ (`\eqref{eq:bet-4}`).
- `Papers.arxiv_2401_18027.dExternalRHFHamiltonianDensity_eq`,
  `Papers.arxiv_2401_18027.dExternalRHFSymplecticForm_eq`: exact reduced RHF Hamiltonian
  density and symplectic form (`\eqref{eq:H4H}`, `\eqref{eq:H4om}`).
- `Papers.arxiv_2401_18027.dExternalRHFHamiltonianDensity_restrict_eq_bAffine`,
  `Papers.arxiv_2401_18027.d4ExternalRHFHamiltonianDensity_restrict_eq_b3Affine`: restriction
  to $\mathbb{E}_+$ yields $\mathcal{H}_{\mathbf{B}_r^{(1)}}$ and
  $\mathcal{H}_{\mathbf{B}_3^{(1)}}$ (`\eqref{eq:Ham-Br}`, `\eqref{eq:Ham-B3}`).
- `Papers.arxiv_2401_18027.counterexample_eq_E4_2a`,
  `Papers.arxiv_2401_18027.counterexample_eq_H4H`: counterexamples to the literal misprints
  in `\eqref{eq:E4.2a}` and `\eqref{eq:H2H}`.

## Source correspondence

- `main.tex` lines 446–672.
-/

public section

namespace Papers.arxiv_2401_18027

open scoped RealInnerProductSpace

/-! ### External $\mathbb{Z}_2$ Involution $\mathcal{C}^\#$ on $\mathbf{D}_{r+1}^{(1)}$ -/

/-- The $\mathbb{Z}_2$ external automorphism $\mathcal{C}^\#$ on $\mathbb{E}^{r+1}$
(`EuclideanSpace ℝ (Fin (r + 1))`) acting by $\mathcal{C}^\#(e_k) = e_k$ for $1 \le k \le r$
and $\mathcal{C}^\#(e_{r+1}) = -e_{r+1}$ (`\eqref{eq:ex4}`, `\eqref{eq:E4.2}`). -/
noncomputable def dExternalInvolution (r : ℕ) :
    EuclideanSpace ℝ (Fin (r + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r + 1)) where
  toFun x := WithLp.toLp 2 fun i ↦ if (i : ℕ) < r then x i else -x i
  map_add' x y := by
    ext i
    change (if (i : ℕ) < r then x i + y i else -(x i + y i)) =
      (if (i : ℕ) < r then x i else -x i) + (if (i : ℕ) < r then y i else -y i)
    split_ifs <;> ring
  map_smul' c x := by
    ext i
    change (if (i : ℕ) < r then c * x i else -(c * x i)) =
      c * (if (i : ℕ) < r then x i else -x i)
    split_ifs <;> ring

/-- Coordinate evaluation of `dExternalInvolution`. -/
@[simp]
theorem dExternalInvolution_apply (r : ℕ) (x : EuclideanSpace ℝ (Fin (r + 1)))
    (i : Fin (r + 1)) :
    dExternalInvolution r x i = if (i : ℕ) < r then x i else -x i := by
  unfold dExternalInvolution
  rfl

/-- `dExternalInvolution r` is an involution: $(\mathcal{C}^\#)^2 = \mathrm{id}$. -/
@[simp]
theorem dExternalInvolution_invol (r : ℕ) (x : EuclideanSpace ℝ (Fin (r + 1))) :
    dExternalInvolution r (dExternalInvolution r x) = x := by
  ext i
  simp only [dExternalInvolution_apply]
  split_ifs <;> ring

/-- Action of `dExternalInvolution r` on standard basis vectors (`\eqref{eq:E4.2}`):
$\mathcal{C}^\#(e_k) = e_k$ for $k < r$ and $\mathcal{C}^\#(e_{r+1}) = -e_{r+1}$. -/
theorem dExternalInvolution_stdBasisVec (r : ℕ) (i : Fin (r + 1)) :
    dExternalInvolution r (stdBasisVec (r + 1) i) =
      if (i : ℕ) < r then stdBasisVec (r + 1) i else -stdBasisVec (r + 1) i := by
  ext j
  by_cases h : (i : ℕ) < r
  · simp only [h, ↓reduceIte, dExternalInvolution_apply, stdBasisVec_apply]
    by_cases hij : i = j
    · subst hij
      simp [h]
    · simp [hij]
  · simp only [h, ↓reduceIte, dExternalInvolution_apply, PiLp.neg_apply, stdBasisVec_apply]
    by_cases hij : i = j
    · subst hij
      simp [h]
    · simp [hij]

/-- `dExternalInvolution r` preserves the Euclidean inner product (`\eqref{eq:*1}`). -/
theorem inner_dExternalInvolution (r : ℕ) (x y : EuclideanSpace ℝ (Fin (r + 1))) :
    ⟪dExternalInvolution r x, dExternalInvolution r y⟫ = ⟪x, y⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    dExternalInvolution_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> ring

/-- `dExternalInvolution r` is self-adjoint with respect to the Euclidean inner product. -/
theorem inner_dExternalInvolution_symm (r : ℕ) (x y : EuclideanSpace ℝ (Fin (r + 1))) :
    ⟪dExternalInvolution r x, y⟫ = ⟪x, dExternalInvolution r y⟫ := by
  calc ⟪dExternalInvolution r x, y⟫
      = ⟪dExternalInvolution r (dExternalInvolution r x), dExternalInvolution r y⟫ :=
        (inner_dExternalInvolution r _ _).symm
    _ = ⟪x, dExternalInvolution r y⟫ := by rw [dExternalInvolution_invol]

/-- Action of $\mathcal{C}^\#$ on the $\mathbf{D}_{r+1}^{(1)}$ roots (`\eqref{eq:E4.2}`):
$\mathcal{C}^\#(\alpha_k) = \alpha_k$ for $0 \le k \le r - 1$. -/
theorem dExternalInvolution_dAffineRoot_le (r : ℕ) (hr : 2 ≤ r) (k : Fin (r + 2))
    (hkr : (k : ℕ) ≤ r - 1) :
    dExternalInvolution r (dAffineRoot r hr k) = dAffineRoot r hr k := by
  by_cases hk0 : (k : ℕ) = 0
  · have hk_eq : k = ⟨0, by omega⟩ := Fin.ext hk0
    rw [hk_eq, dAffineRoot_zero, map_neg, map_add,
      dExternalInvolution_stdBasisVec, dExternalInvolution_stdBasisVec]
    have h0 : (0 : ℕ) < r := by omega
    have h1 : (1 : ℕ) < r := by omega
    simp [h0, h1]
  · rw [dAffineRoot_of_pos_le r hr k (by omega) (by omega), map_sub,
      dExternalInvolution_stdBasisVec, dExternalInvolution_stdBasisVec]
    have ha : (k : ℕ) - 1 < r := by omega
    have hb : (k : ℕ) < r := by omega
    simp [ha, hb]

/-- Action of $\mathcal{C}^\#$ on $\alpha_r$ (`\eqref{eq:E4.2}`):
$\mathcal{C}^\#(\alpha_r) = \alpha_{r+1}$. -/
theorem dExternalInvolution_dAffineRoot_penultimate (r : ℕ) (hr : 2 ≤ r) :
    dExternalInvolution r (dAffineRoot r hr ⟨r, by omega⟩) =
      dAffineRoot r hr ⟨r + 1, by omega⟩ := by
  rw [dAffineRoot_of_pos_le r hr ⟨r, by omega⟩ (by simp; omega) (by simp), dAffineRoot_last,
    map_sub, dExternalInvolution_stdBasisVec, dExternalInvolution_stdBasisVec]
  have ha : r - 1 < r := by omega
  have hb : ¬ (r < r) := Nat.lt_irrefl r
  simp only [ha, hb, ↓reduceIte]
  module

/-- Action of $\mathcal{C}^\#$ on $\alpha_{r+1}$ (`\eqref{eq:E4.2}`):
$\mathcal{C}^\#(\alpha_{r+1}) = \alpha_r$. -/
theorem dExternalInvolution_dAffineRoot_last (r : ℕ) (hr : 2 ≤ r) :
    dExternalInvolution r (dAffineRoot r hr ⟨r + 1, by omega⟩) =
      dAffineRoot r hr ⟨r, by omega⟩ := by
  calc dExternalInvolution r (dAffineRoot r hr ⟨r + 1, by omega⟩)
      = dExternalInvolution r (dExternalInvolution r (dAffineRoot r hr ⟨r, by omega⟩)) := by
        rw [dExternalInvolution_dAffineRoot_penultimate r hr]
    _ = dAffineRoot r hr ⟨r, by omega⟩ := dExternalInvolution_invol r _

/-- Permutation action $\mathcal{C}^\#(\alpha_k) = \alpha_{\sigma(k)}$ on the admissible root
system of $\mathbf{D}_{r+1}^{(1)}$ where $\sigma = (r, r+1)$ swaps the last two leaves
(`\eqref{eq:E4.2}`), preserving the Kac marks (`dAffineMark r (σ k) = dAffineMark r k`). -/
theorem dExternalInvolution_dAffineRoot_perm (r : ℕ) (hr : 2 ≤ r) (k : Fin (r + 2)) :
    dExternalInvolution r (dAffineRoot r hr k) =
      dAffineRoot r hr (Equiv.swap ⟨r, by omega⟩ ⟨r + 1, by omega⟩ k) ∧
      dAffineMark r (Equiv.swap ⟨r, by omega⟩ ⟨r + 1, by omega⟩ k) = dAffineMark r k := by
  by_cases hkr : k = ⟨r, by omega⟩
  · subst hkr
    simp only [Equiv.swap_apply_left, dAffineMark_penultimate r (by omega), dAffineMark_last]
    exact ⟨dExternalInvolution_dAffineRoot_penultimate r hr, trivial⟩
  · by_cases hk1 : k = ⟨r + 1, by omega⟩
    · subst hk1
      simp only [Equiv.swap_apply_right, dAffineMark_penultimate r (by omega), dAffineMark_last]
      exact ⟨dExternalInvolution_dAffineRoot_last r hr, trivial⟩
    · have hswap : Equiv.swap ⟨r, by omega⟩ ⟨r + 1, by omega⟩ k = k :=
        Equiv.swap_apply_of_ne_of_ne hkr hk1
      rw [hswap]
      have hlt : (k : ℕ) < r + 2 := k.isLt
      have hne_r : (k : ℕ) ≠ r := fun h ↦ hkr (Fin.ext h)
      have hne_r1 : (k : ℕ) ≠ r + 1 := fun h ↦ hk1 (Fin.ext h)
      exact ⟨dExternalInvolution_dAffineRoot_le r hr k (by omega), rfl⟩

/-! ### Eigenspace Embeddings $\mathbb{E}_+, \mathbb{E}_-$ and Averaged Roots $\beta_k, \gamma_k$ -/

/-- Isometric embedding $\iota_+ : \mathbb{E}^r \to_{\mathbb{R}} \mathbb{E}^{r+1}$ onto the
$+1$-eigenspace $\mathbb{E}_+ = \ker(\mathcal{C}^\# - \mathrm{id})$ (`\eqref{eq:p-pm4}`),
setting the $(r+1)$-st coordinate to $0$. -/
noncomputable def embedBPlus (r : ℕ) :
    EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r + 1)) where
  toFun q := WithLp.toLp 2 fun i ↦ if hi : (i : ℕ) < r then q ⟨(i : ℕ), hi⟩ else 0
  map_add' q₁ q₂ := by
    ext i
    change (if hi : (i : ℕ) < r then q₁ ⟨(i : ℕ), hi⟩ + q₂ ⟨(i : ℕ), hi⟩ else 0) =
      (if hi : (i : ℕ) < r then q₁ ⟨(i : ℕ), hi⟩ else 0) +
        (if hi : (i : ℕ) < r then q₂ ⟨(i : ℕ), hi⟩ else 0)
    split_ifs <;> ring
  map_smul' c q := by
    ext i
    change (if hi : (i : ℕ) < r then c * q ⟨(i : ℕ), hi⟩ else 0) =
      c * (if hi : (i : ℕ) < r then q ⟨(i : ℕ), hi⟩ else 0)
    split_ifs <;> ring

/-- Coordinate evaluation of `embedBPlus`. -/
@[simp]
theorem embedBPlus_apply (r : ℕ) (q : EuclideanSpace ℝ (Fin r)) (i : Fin (r + 1)) :
    embedBPlus r q i = if hi : (i : ℕ) < r then q ⟨(i : ℕ), hi⟩ else 0 := by
  unfold embedBPlus
  rfl

/-- `embedBPlus r` maps into the $+1$-eigenspace $\mathbb{E}_+$ of `dExternalInvolution r`. -/
@[simp]
theorem dExternalInvolution_embedBPlus (r : ℕ) (q : EuclideanSpace ℝ (Fin r)) :
    dExternalInvolution r (embedBPlus r q) = embedBPlus r q := by
  ext i
  simp only [dExternalInvolution_apply, embedBPlus_apply]
  split_ifs <;> ring

/-- `embedBPlus r` preserves inner products. -/
theorem inner_embedBPlus (r : ℕ) (u w : EuclideanSpace ℝ (Fin r)) :
    ⟪embedBPlus r u, embedBPlus r w⟫ = ⟪u, w⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, embedBPlus_apply,
    Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.val_last,
    lt_self_iff_false, mul_zero, add_zero]

/-- `embedBPlus r` sends the $j$-th basis vector of $\mathbb{E}^r$ to the $j$-th basis vector
of $\mathbb{E}^{r+1}$. -/
theorem embedBPlus_stdBasisVec (r : ℕ) (j : Fin r) :
    embedBPlus r (stdBasisVec r j) = stdBasisVec (r + 1) j.castSucc := by
  ext i
  simp only [embedBPlus_apply, stdBasisVec_apply]
  by_cases hi : (i : ℕ) < r
  · simp only [hi, ↓reduceDIte]
    have heq : j = ⟨(i : ℕ), hi⟩ ↔ j.castSucc = i := by
      simp [Fin.ext_iff]
    simp [heq]
  · simp only [hi, ↓reduceDIte]
    have hne : j.castSucc ≠ i := fun h ↦ hi (by rw [← h]; exact j.isLt)
    simp [hne]

/-- Embedding $\iota_- : \mathbb{R} \to_{\mathbb{R}} \mathbb{E}^{r+1}$ onto the $1$-dimensional
$-1$-eigenspace $\mathbb{E}_- = \mathrm{span}\{e_{r+1}\}$ (`\eqref{eq:p-pm4}`). -/
noncomputable def embedBMinus (r : ℕ) (c : ℝ) : EuclideanSpace ℝ (Fin (r + 1)) :=
  c • stdBasisVec (r + 1) ⟨r, by omega⟩

/-- Coordinate evaluation of `embedBMinus`. -/
@[simp]
theorem embedBMinus_apply (r : ℕ) (c : ℝ) (i : Fin (r + 1)) :
    embedBMinus r c i = if (i : ℕ) = r then c else 0 := by
  unfold embedBMinus
  simp only [PiLp.smul_apply, stdBasisVec_apply, smul_eq_mul]
  by_cases h : (⟨r, by omega⟩ : Fin (r + 1)) = i
  · have hval : (i : ℕ) = r := by rw [← h]
    simp [h, hval]
  · have hval : (i : ℕ) ≠ r := fun hv ↦ h (Fin.ext hv.symm)
    simp [h, hval]

/-- `embedBMinus r c` lies in the $-1$-eigenspace $\mathbb{E}_-$ of `dExternalInvolution r`. -/
@[simp]
theorem dExternalInvolution_embedBMinus (r : ℕ) (c : ℝ) :
    dExternalInvolution r (embedBMinus r c) = -embedBMinus r c := by
  ext i
  simp only [dExternalInvolution_apply, embedBMinus_apply, PiLp.neg_apply]
  have hilt : (i : ℕ) < r + 1 := i.isLt
  by_cases hir : (i : ℕ) = r
  · simp [hir]
  · simp [hir]

/-- Inner product of two vectors in $\mathbb{E}_-$. -/
theorem inner_embedBMinus (r : ℕ) (c₁ c₂ : ℝ) :
    ⟪embedBMinus r c₁, embedBMinus r c₂⟫ = c₁ * c₂ := by
  unfold embedBMinus
  rw [real_inner_smul_left, real_inner_smul_right, inner_stdBasisVec_stdBasisVec]
  simp

/-- A phase-space point $((\iota_+ \mathbf{q}^+, \iota_+ \mathbf{p}^+), (\iota_- q_{r+1}^-,
\iota_- p_{r+1}^-))$ lies in the $\tilde{\mathcal{C}}$-invariant RHF subspace
$\mathcal{M}_+^{\mathbb{C}}$ (`\eqref{eq:M-c}`, `\eqref{eq:p-pm4}`). -/
theorem isInRHFSubspace_dExternalInvolution (r : ℕ)
    (qPlus pPlus : EuclideanSpace ℝ (Fin r)) (qMinus pMinus : ℝ) :
    IsInRHFSubspace (dExternalInvolution r)
      ((embedBPlus r qPlus, embedBPlus r pPlus),
        (embedBMinus r qMinus, embedBMinus r pMinus)) := by
  rw [isInRHFSubspace_iff]
  exact ⟨dExternalInvolution_embedBPlus r qPlus, dExternalInvolution_embedBPlus r pPlus,
    dExternalInvolution_embedBMinus r qMinus, dExternalInvolution_embedBMinus r pMinus⟩

/-- Averaged roots $\beta_k = \frac{1}{2}(\alpha_k + \mathcal{C}^\#(\alpha_k))$ for
$0 \le k \le r - 1$ coincide with the first $r$ admissible roots of $\mathbf{B}_r^{(1)}$
(`\eqref{eq:bet-4}`). -/
theorem rhfAvgRoot_dAffineRoot_le (r : ℕ) (hr : 2 ≤ r) (k : Fin (r + 2))
    (hkr : (k : ℕ) ≤ r - 1) :
    rhfAvgRoot (dExternalInvolution r) (dAffineRoot r hr k) =
      embedBPlus r (bAffineRoot r hr ⟨(k : ℕ), by omega⟩) := by
  rw [rhfAvgRoot_def, dExternalInvolution_dAffineRoot_le r hr k hkr]
  have hhalf : (1 / 2 : ℝ) • (dAffineRoot r hr k + dAffineRoot r hr k) = dAffineRoot r hr k := by
    module
  rw [hhalf]
  by_cases hk0 : (k : ℕ) = 0
  · have h1 : dAffineRoot r hr k = dAffineRoot r hr ⟨0, by omega⟩ :=
      congrArg (dAffineRoot r hr) (Fin.ext hk0)
    have h2 : (⟨(k : ℕ), by omega⟩ : Fin (r + 1)) = ⟨0, by omega⟩ := Fin.ext hk0
    rw [h1, h2, dAffineRoot_zero, bAffineRoot_zero, map_neg, map_add,
      embedBPlus_stdBasisVec, embedBPlus_stdBasisVec]
    rfl
  · rw [dAffineRoot_of_pos_le r hr k (by omega) (by omega),
      bAffineRoot_of_pos_le r hr ⟨(k : ℕ), by omega⟩ (by simp; omega) (by simp; omega),
      map_sub, embedBPlus_stdBasisVec, embedBPlus_stdBasisVec]
    rfl

/-- Averaged root $\beta_r = \frac{1}{2}(\alpha_r + \mathcal{C}^\#(\alpha_r)) = e_r$
coincides with the short affine root of $\mathbf{B}_r^{(1)}$ (`\eqref{eq:bet-4}`). -/
theorem rhfAvgRoot_dAffineRoot_penultimate (r : ℕ) (hr : 2 ≤ r) :
    rhfAvgRoot (dExternalInvolution r) (dAffineRoot r hr ⟨r, by omega⟩) =
      embedBPlus r (bAffineRoot r hr ⟨r, by omega⟩) := by
  rw [rhfAvgRoot_def, dExternalInvolution_dAffineRoot_penultimate r hr,
    dAffineRoot_of_pos_le r hr ⟨r, by omega⟩ (by simp; omega) (by simp),
    dAffineRoot_last, bAffineRoot_last, embedBPlus_stdBasisVec]
  have heq : (⟨r - 1, by omega⟩ : Fin r).castSucc = ⟨r - 1, by omega⟩ := rfl
  rw [heq]
  module

/-- Averaged root $\frac{1}{2}(\alpha_{r+1} + \mathcal{C}^\#(\alpha_{r+1})) = e_r$
also coincides with $\beta_r$ (`\eqref{eq:bet-4}`). -/
theorem rhfAvgRoot_dAffineRoot_last (r : ℕ) (hr : 2 ≤ r) :
    rhfAvgRoot (dExternalInvolution r) (dAffineRoot r hr ⟨r + 1, by omega⟩) =
      embedBPlus r (bAffineRoot r hr ⟨r, by omega⟩) := by
  rw [rhfAvgRoot_def, dExternalInvolution_dAffineRoot_last r hr]
  have hcomm : dAffineRoot r hr ⟨r + 1, by omega⟩ + dAffineRoot r hr ⟨r, by omega⟩ =
      dAffineRoot r hr ⟨r, by omega⟩ + dAffineRoot r hr ⟨r + 1, by omega⟩ :=
    add_comm _ _
  rw [hcomm, ← dExternalInvolution_dAffineRoot_penultimate r hr, ← rhfAvgRoot_def]
  exact rhfAvgRoot_dAffineRoot_penultimate r hr

/-- Anti-averaged roots $\gamma_k = \frac{1}{2}(\alpha_k - \mathcal{C}^\#(\alpha_k)) = 0$
for $0 \le k \le r - 1$ (`\eqref{eq:gam-4}`). -/
theorem rhfAntiAvgRoot_dAffineRoot_le (r : ℕ) (hr : 2 ≤ r) (k : Fin (r + 2))
    (hkr : (k : ℕ) ≤ r - 1) :
    rhfAntiAvgRoot (dExternalInvolution r) (dAffineRoot r hr k) = 0 := by
  rw [rhfAntiAvgRoot_def, dExternalInvolution_dAffineRoot_le r hr k hkr, sub_self, smul_zero]

/-- Anti-averaged root $\gamma_r = \frac{1}{2}(\alpha_r - \mathcal{C}^\#(\alpha_r)) = -e_{r+1}$
spanning $\mathbb{E}_-$ (`\eqref{eq:gam-4}`). -/
theorem rhfAntiAvgRoot_dAffineRoot_penultimate (r : ℕ) (hr : 2 ≤ r) :
    rhfAntiAvgRoot (dExternalInvolution r) (dAffineRoot r hr ⟨r, by omega⟩) =
      -stdBasisVec (r + 1) ⟨r, by omega⟩ := by
  rw [rhfAntiAvgRoot_def, dExternalInvolution_dAffineRoot_penultimate r hr,
    dAffineRoot_of_pos_le r hr ⟨r, by omega⟩ (by simp; omega) (by simp), dAffineRoot_last]
  module

/-- Anti-averaged root $\gamma_{r+1} = \frac{1}{2}(\alpha_{r+1} - \mathcal{C}^\#(\alpha_{r+1})) =
e_{r+1}$ (`\eqref{eq:gam-4}`). -/
theorem rhfAntiAvgRoot_dAffineRoot_last (r : ℕ) (hr : 2 ≤ r) :
    rhfAntiAvgRoot (dExternalInvolution r) (dAffineRoot r hr ⟨r + 1, by omega⟩) =
      stdBasisVec (r + 1) ⟨r, by omega⟩ := by
  rw [rhfAntiAvgRoot_def, dExternalInvolution_dAffineRoot_last r hr,
    dAffineRoot_of_pos_le r hr ⟨r, by omega⟩ (by simp; omega) (by simp), dAffineRoot_last]
  module

/-! ### Reduced RHF Hamiltonian & Symplectic Form (`\eqref{eq:H4H}`, `\eqref{eq:H4om}`) -/

/-- Exact reduced RHF Hamiltonian density for $\mathbf{D}_{r+1}^{(1)} \to \mathbf{B}_r^{(1)}$
($r \ge 3$) on $\mathcal{M}_+^{\mathbb{C}}$ (`\eqref{eq:H4H}`, with the two tail roots
$\alpha_r, \alpha_{r+1}$ combining into $2 e^{-2 q_r^+} \cos(2 q_{r+1}^-)$ and the affine root
$\alpha_0$ contributing $e^{2(q_1^+ + q_2^+)}$):
$$\mathcal{H}^{\mathbb{R}} = \frac{1}{2}\sum_{k=1}^r (p_k^+)^2 - \frac{1}{2}(p_{r+1}^-)^2 +
e^{2(q_1^+ + q_2^+)} + \sum_{k=1}^{r-1} n_k e^{2(q_{k+1}^+ - q_k^+)} +
2 e^{-2 q_r^+} \cos(2 q_{r+1}^-).$$ -/
theorem dExternalRHFHamiltonianDensity_eq (r : ℕ) (hr : 3 ≤ r)
    (qPlus pPlus : EuclideanSpace ℝ (Fin r)) (qMinus pMinus : ℝ) :
    complexifiedHamiltonianDensity (dAffineRoot r (by omega)) (dAffineMark r)
      ((embedBPlus r qPlus, embedBPlus r pPlus),
        (embedBMinus r qMinus, embedBMinus r pMinus)) =
      (1 / 2 : ℝ) * ∑ k : Fin r, (pPlus k) ^ 2 - (1 / 2 : ℝ) * pMinus ^ 2 +
        Real.exp (2 * (qPlus ⟨0, by omega⟩ + qPlus ⟨1, by omega⟩)) +
        (∑ m : Fin (r - 1),
          bAffineMark r ⟨(m : ℕ) + 1, by omega⟩ *
            Real.exp (2 * (qPlus ⟨(m : ℕ) + 1, by omega⟩ - qPlus ⟨(m : ℕ), by omega⟩))) +
        2 * Real.exp (-2 * qPlus ⟨r - 1, by omega⟩) * Real.cos (2 * qMinus) := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 3 := ⟨r - 3, by omega⟩
  rw [complexifiedHamiltonianDensity_on_rhfSubspace
    (dAffineRoot (r' + 3) (by omega)) (dAffineMark (r' + 3)) (dExternalInvolution (r' + 3))
    (inner_dExternalInvolution_symm (r' + 3)) _ _ _ _
    (isInRHFSubspace_dExternalInvolution (r' + 3) qPlus pPlus qMinus pMinus),
    inner_embedBPlus, inner_embedBMinus]
  have hkinPlus : (1 / 2 : ℝ) * ⟪pPlus, pPlus⟫ =
      (1 / 2 : ℝ) * ∑ k : Fin (r' + 3), (pPlus k) ^ 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, sq]
  rw [hkinPlus]
  have hpot : ∑ k : Fin (r' + 3 + 2),
      dAffineMark (r' + 3) k *
        Real.exp (-2 * ⟪rhfAvgRoot (dExternalInvolution (r' + 3))
          (dAffineRoot (r' + 3) (by omega) k), embedBPlus (r' + 3) qPlus⟫) *
        Real.cos (2 * ⟪rhfAntiAvgRoot (dExternalInvolution (r' + 3))
          (dAffineRoot (r' + 3) (by omega) k), embedBMinus (r' + 3) qMinus⟫) =
      Real.exp (2 * (qPlus ⟨0, by omega⟩ + qPlus ⟨1, by omega⟩)) +
      (∑ m : Fin (r' + 2),
        bAffineMark (r' + 3) ⟨(m : ℕ) + 1, by omega⟩ *
          Real.exp (2 * (qPlus ⟨(m : ℕ) + 1, by omega⟩ - qPlus ⟨(m : ℕ), by omega⟩))) +
      2 * Real.exp (-2 * qPlus ⟨r' + 2, by omega⟩) * Real.cos (2 * qMinus) := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    have h0 : ((0 : Fin (r' + 3)).castSucc.castSucc : Fin (r' + 3 + 2)) = ⟨0, by omega⟩ := rfl
    have hr_pen : ((Fin.last (r' + 3)).castSucc : Fin (r' + 3 + 2)) = ⟨r' + 3, by omega⟩ := rfl
    have hr_last : (Fin.last (r' + 3 + 1) : Fin (r' + 3 + 2)) = ⟨r' + 3 + 1, by omega⟩ := rfl
    rw [h0, hr_pen, hr_last,
      rhfAvgRoot_dAffineRoot_le (r' + 3) (by omega) ⟨0, by omega⟩ (by simp),
      rhfAntiAvgRoot_dAffineRoot_le (r' + 3) (by omega) ⟨0, by omega⟩ (by simp),
      rhfAvgRoot_dAffineRoot_penultimate (r' + 3) (by omega),
      rhfAntiAvgRoot_dAffineRoot_penultimate (r' + 3) (by omega),
      rhfAvgRoot_dAffineRoot_last (r' + 3) (by omega),
      rhfAntiAvgRoot_dAffineRoot_last (r' + 3) (by omega),
      inner_embedBPlus]
    simp only [dAffineMark_zero, dAffineMark_penultimate (r' + 3) (by omega), dAffineMark_last,
      bAffineRoot_zero, bAffineRoot_last, inner_zero_left, inner_neg_left, inner_add_left,
      inner_stdBasisVec_left, embedBMinus_apply, ↓reduceIte, Real.cos_zero,
      mul_zero, mul_one, one_mul]
    have hsum_congr : ∑ m : Fin (r' + 2),
        dAffineMark (r' + 3) ((m.succ).castSucc.castSucc) *
          Real.exp (-2 * ⟪rhfAvgRoot (dExternalInvolution (r' + 3))
            (dAffineRoot (r' + 3) (by omega) ((m.succ).castSucc.castSucc)),
            embedBPlus (r' + 3) qPlus⟫) *
          Real.cos (2 * ⟪rhfAntiAvgRoot (dExternalInvolution (r' + 3))
            (dAffineRoot (r' + 3) (by omega) ((m.succ).castSucc.castSucc)),
            embedBMinus (r' + 3) qMinus⟫) =
        ∑ m : Fin (r' + 2),
          bAffineMark (r' + 3) ⟨(m : ℕ) + 1, by omega⟩ *
            Real.exp (2 * (qPlus ⟨(m : ℕ) + 1, by omega⟩ - qPlus ⟨(m : ℕ), by omega⟩)) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hm := m.isLt
      have hidx : ((m.succ).castSucc.castSucc : Fin (r' + 3 + 2)) =
          ⟨(m : ℕ) + 1, by omega⟩ := Fin.ext (by simp)
      rw [hidx,
        rhfAvgRoot_dAffineRoot_le (r' + 3) (by omega) ⟨(m : ℕ) + 1, by omega⟩ (by simp; omega),
        rhfAntiAvgRoot_dAffineRoot_le (r' + 3) (by omega) ⟨(m : ℕ) + 1, by omega⟩ (by simp; omega),
        inner_embedBPlus,
        bAffineRoot_of_pos_le (r' + 3) (by omega) ⟨(m : ℕ) + 1, by omega⟩
          (by simp) (by simp; omega)]
      have hmark_eq : dAffineMark (r' + 3) ⟨(m : ℕ) + 1, by omega⟩ =
          bAffineMark (r' + 3) ⟨(m : ℕ) + 1, by omega⟩ := by
        by_cases hm2 : 2 ≤ (m : ℕ) + 1
        · rw [dAffineMark_interior (r' + 3) ⟨(m : ℕ) + 1, by omega⟩ hm2 (by simp; omega),
            bAffineMark_ge_two (r' + 3) ⟨(m : ℕ) + 1, by omega⟩ hm2]
        · have hm0 : (m : ℕ) = 0 := by omega
          have hfin1 : (⟨(m : ℕ) + 1, by omega⟩ : Fin (r' + 5)) = ⟨1, by omega⟩ :=
            Fin.ext (by simp [hm0])
          have hfin1' : (⟨(m : ℕ) + 1, by omega⟩ : Fin (r' + 4)) = ⟨1, by omega⟩ :=
            Fin.ext (by simp [hm0])
          rw [hfin1, hfin1', dAffineMark_one, bAffineMark_one (r' + 3) (by omega)]
      rw [hmark_eq]
      simp only [inner_zero_left, inner_sub_left, inner_stdBasisVec_left, Nat.add_sub_cancel,
        mul_zero, Real.cos_zero, mul_one]
      congr 2
      ring
    rw [hsum_congr]
    simp only [inner_embedBPlus, inner_stdBasisVec_left]
    have hcos : Real.cos (2 * -qMinus) = Real.cos (2 * qMinus) := by rw [mul_neg, Real.cos_neg]
    rw [hcos]
    have hexp0 : -2 * -(qPlus ⟨0, by omega⟩ + qPlus ⟨1, by omega⟩) =
        2 * (qPlus ⟨0, by omega⟩ + qPlus ⟨1, by omega⟩) := by ring
    have hsub : (⟨r' + 3 - 1, by omega⟩ : Fin (r' + 3)) = ⟨r' + 2, by omega⟩ :=
      Fin.ext (by simp)
    rw [hexp0, hsub]
    ring
  have hsub : (⟨r' + 3 - 1, by omega⟩ : Fin (r' + 3)) = ⟨r' + 2, by omega⟩ :=
    Fin.ext (by simp)
  rw [hpot]
  simp only [hsub]
  have hsq : (1 / 2 : ℝ) * (pMinus * pMinus) = (1 / 2 : ℝ) * pMinus ^ 2 := by ring
  rw [hsq]
  ac_rfl

/-- Pullback of the complexified symplectic form $\omega^{\mathbb{C}}$ onto
$\mathcal{M}_+^{\mathbb{C}}$ (`\eqref{eq:H4om}`):
$$\omega^{\mathbb{C}} = \omega_{\mathbf{B}_r^{(1)}} -
(\delta q_{r+1}^- \wedge \delta p_{r+1}^-).$$ -/
theorem dExternalRHFSymplecticForm_eq (r : ℕ)
    (dq₁ dp₁ dq₂ dp₂ : EuclideanSpace ℝ (Fin r))
    (dq₁m dp₁m dq₂m dp₂m : ℝ) :
    complexifiedSymplecticForm (EuclideanSpace ℝ (Fin (r + 1)))
      ((embedBPlus r dq₁, embedBPlus r dp₁), (embedBMinus r dq₁m, embedBMinus r dp₁m))
      ((embedBPlus r dq₂, embedBPlus r dp₂), (embedBMinus r dq₂m, embedBMinus r dp₂m)) =
      atftSymplecticForm (EuclideanSpace ℝ (Fin r)) (dq₁, dp₁) (dq₂, dp₂) -
        (dq₁m * dp₂m - dp₁m * dq₂m) := by
  simp only [complexifiedSymplecticForm_apply, atftSymplecticForm_apply,
    inner_embedBPlus, inner_embedBMinus]

/-- Restriction of the reduced $\mathbf{D}_{r+1}^{(1)}$ RHF Hamiltonian density onto
$\mathbb{E}_+$ ($q_{r+1}^- = 0, p_{r+1}^- = 0$) recovers the canonical ATFT Hamiltonian density
of $\mathbf{B}_r^{(1)}$ (`\eqref{eq:Ham-Br}`, Proposition 1 `\eqref{eq:rhf}`). -/
theorem dExternalRHFHamiltonianDensity_restrict_eq_bAffine (r : ℕ) (hr : 3 ≤ r)
    (qPlus pPlus : EuclideanSpace ℝ (Fin r)) :
    complexifiedHamiltonianDensity (dAffineRoot r (by omega)) (dAffineMark r)
      ((embedBPlus r qPlus, embedBPlus r pPlus), (0, 0)) =
      atftRawHamiltonianDensity (bAffineRoot r (by omega)) (bAffineMark r) (qPlus, pPlus) := by
  have hzero : embedBMinus r 0 = 0 := by
    unfold embedBMinus
    simp
  rw [← hzero, dExternalRHFHamiltonianDensity_eq r hr qPlus pPlus 0 0,
    bAffineHamiltonianDensity_eq r (by omega) qPlus pPlus]
  simp

/-! ### Special Case $r = 3$: $\mathbf{D}_4^{(1)} \to \mathbf{B}_3^{(1)}$ (`\eqref{eq:E4.2a}`) -/

/-- Reduced RHF Hamiltonian density for $\mathbf{D}_4^{(1)} \to \mathbf{B}_3^{(1)}$ ($r = 3$,
`\eqref{eq:H2H}` repaired). -/
theorem d4ExternalRHFHamiltonianDensity_eq
    (qPlus pPlus : EuclideanSpace ℝ (Fin 3)) (qMinus pMinus : ℝ) :
    complexifiedHamiltonianDensity (dAffineRoot 3 (by omega)) (dAffineMark 3)
      ((embedBPlus 3 qPlus, embedBPlus 3 pPlus),
        (embedBMinus 3 qMinus, embedBMinus 3 pMinus)) =
      (1 / 2 : ℝ) * ((pPlus 0) ^ 2 + (pPlus 1) ^ 2 + (pPlus 2) ^ 2) -
        (1 / 2 : ℝ) * pMinus ^ 2 +
        Real.exp (2 * (qPlus 1 - qPlus 0)) +
        2 * Real.exp (2 * (qPlus 2 - qPlus 1)) +
        2 * Real.exp (-2 * qPlus 2) * Real.cos (2 * qMinus) +
        Real.exp (2 * (qPlus 0 + qPlus 1)) := by
  rw [dExternalRHFHamiltonianDensity_eq 3 (by omega) qPlus pPlus qMinus pMinus,
    Fin.sum_univ_three, Fin.sum_univ_two]
  have hm1 : bAffineMark 3 ⟨1, by omega⟩ = 1 := bAffineMark_one 3 (by omega)
  have hm2 : bAffineMark 3 ⟨2, by omega⟩ = 2 := bAffineMark_ge_two 3 ⟨2, by omega⟩ (by simp)
  have h0 : (⟨0, by omega⟩ : Fin 3) = 0 := rfl
  have h1 : (⟨1, by omega⟩ : Fin 3) = 1 := rfl
  have h2 : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
  simp only [Fin.val_zero, Fin.val_one, Nat.zero_add, Nat.reduceAdd, hm1, hm2,
    h0, h1, h2, one_mul]
  ring

/-- Restriction of the $\mathbf{D}_4^{(1)}$ RHF Hamiltonian density onto $\mathbb{E}_+$
($q_4^- = 0, p_4^- = 0$) recovers $\mathcal{H}_{\mathbf{B}_3^{(1)}}$ (`\eqref{eq:Ham-B3}`,
Proposition 1 `\eqref{eq:rhf}`). -/
theorem d4ExternalRHFHamiltonianDensity_restrict_eq_b3Affine
    (qPlus pPlus : EuclideanSpace ℝ (Fin 3)) :
    complexifiedHamiltonianDensity (dAffineRoot 3 (by omega)) (dAffineMark 3)
      ((embedBPlus 3 qPlus, embedBPlus 3 pPlus), (0, 0)) =
      atftRawHamiltonianDensity (bAffineRoot 3 (by omega)) (bAffineMark 3) (qPlus, pPlus) :=
  dExternalRHFHamiltonianDensity_restrict_eq_bAffine 3 (by omega) qPlus pPlus

/-! ### Counterexamples to Literal Misprints in `\eqref{eq:E4.2a}` and `\eqref{eq:H2H}` -/

/-- Counterexample showing that the literal basis swap $e_3 \leftrightarrow e_4$ written in
`\eqref{eq:E4.2a}` (`main.tex:643-644`) does not fix $\alpha_2 = e_2 - e_3$ and maps
$\alpha_3 = e_3 - e_4$ to $-\alpha_3$ rather than $\alpha_4 = e_3 + e_4$. -/
theorem counterexample_eq_E4_2a :
    let swap34 : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
      { toFun := fun x ↦ WithLp.toLp 2 ![x 0, x 1, x 3, x 2]
        map_add' := fun x y ↦ by ext i; fin_cases i <;> rfl
        map_smul' := fun c x ↦ by ext i; fin_cases i <;> rfl }
    swap34 (dAffineRoot 3 (by omega) ⟨2, by omega⟩) ≠
        dAffineRoot 3 (by omega) ⟨2, by omega⟩ ∧
      swap34 (dAffineRoot 3 (by omega) ⟨3, by omega⟩) =
        -dAffineRoot 3 (by omega) ⟨3, by omega⟩ := by
  dsimp only
  have ha2 : dAffineRoot 3 (by omega) ⟨2, by omega⟩ =
      stdBasisVec 4 1 - stdBasisVec 4 2 :=
    dAffineRoot_of_pos_le 3 (by omega) ⟨2, by omega⟩ (by simp) (by simp)
  have ha3 : dAffineRoot 3 (by omega) ⟨3, by omega⟩ =
      stdBasisVec 4 2 - stdBasisVec 4 3 :=
    dAffineRoot_of_pos_le 3 (by omega) ⟨3, by omega⟩ (by simp) (by simp)
  rw [ha2, ha3]
  constructor
  · intro h
    have h2 := congrFun (congrArg WithLp.ofLp h) 2
    simp [stdBasisVec_apply] at h2
  · ext i
    fin_cases i <;> simp [stdBasisVec_apply]

/-- Counterexample at $r = 3$, $\mathbf{q}^+ = 0$, $\mathbf{p}^+ = 0$, $q_4^- = \pi / 2$,
$p_4^- = 0$ showing that the true RHF Hamiltonian density of $\mathbf{D}_4^{(1)}$ evaluates to
$2$, whereas the literal formula in `\eqref{eq:H2H}` (`main.tex:663`, which omits
$e^{2(q_1^+ + q_2^+)}$ and writes $\cos q_4^-$ instead of $\cos(2 q_4^-)$) evaluates to $3$. -/
theorem counterexample_eq_H4H :
    complexifiedHamiltonianDensity (dAffineRoot 3 (by omega)) (dAffineMark 3)
      ((embedBPlus 3 0, embedBPlus 3 0),
        (embedBMinus 3 (Real.pi / 2), embedBMinus 3 0)) = 2 ∧
    ((1 / 2 : ℝ) * (0 ^ 2 + 0 ^ 2 + 0 ^ 2) - (1 / 2 : ℝ) * 0 ^ 2 +
      Real.exp (2 * (0 - 0)) + 2 * Real.exp (2 * (0 - 0)) +
      2 * Real.exp (-2 * 0) * Real.cos (Real.pi / 2)) = 3 := by
  constructor
  · rw [d4ExternalRHFHamiltonianDensity_eq]
    have h2pi : 2 * (Real.pi / 2) = Real.pi := by ring
    simp [h2pi, Real.cos_pi]
    norm_num
  · simp [Real.cos_pi_div_two]
    norm_num

end Papers.arxiv_2401_18027
