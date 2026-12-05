module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oskar Kędzierski, "Generalized Wedderburn
   Rank Reduction", arXiv:2406.03992, https://arxiv.org/abs/2406.03992. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03992.GrevilleAndClassic

/-!
# Generalized Wedderburn Rank Reduction and Matrix Decomposition

This module formalizes Section 5 (`generalized_wedd.tex`) and Section 6 (`wedd_decomp.tex`) of
Oskar Kędzierski, *Generalized Wedderburn Rank Reduction* (`arXiv:2406.03992v1`) over an arbitrary
star-ordered field `R` under standard Lean axioms:

1. **Core definitions**:
   - `genWedderburn`: $B = A - (AX)(Y^*AX)^+(Y^*A)$.
   - `wedderburnLeftProj`: $P = (AX)(Y^*AX)^+Y^*$.
   - `wedderburnRightProj`: $Q = X(Y^*AX)^+(Y^*A)$.
2. **Section 5 (`generalized_wedd.tex`)**:
   - **Theorem 5.1**: `rank_mul_pinv_conjTranspose_mul_mul`,
     `disjoint_ker_range_mul_pinv`, `ker_genWedderburn`, `rank_genWedderburn`, and
     `rank_genWedderburn_eq_sub`.
   - **Corollary 5.2**: `rank_conjTranspose_mul_self_mul_conjTranspose` and
     `self_eq_mul_conjTranspose_mul_pinv_mul_conjTranspose_mul`.
   - **Lemma 5.3**: `isIdempotentElem_genWedderburn`.
   - **Corollary 5.4**: `genWedderburn_conjTranspose`,
     `isHermitian_genWedderburn_iff`, `isOrthProjection_genWedderburn_iff`,
     `isOrthProjection_genWedderburn_of_eq`, together with
     `counterexample_orthProjection_genWedderburn_not_hermitian` showing that reducing an
     orthogonal projection with $X \neq Y$ need not preserve Hermiticity.
   - **Lemma 5.5**: `genWedderburn_eq_sub_leftProj_mul`, `genWedderburn_eq_one_sub_leftProj_mul`,
     `genWedderburn_eq_sub_mul_rightProj`, `genWedderburn_eq_mul_one_sub_rightProj`,
     `isIdempotentElem_wedderburnLeftProj`, `isIdempotentElem_wedderburnRightProj`,
     `rank_wedderburnLeftProj`, `rank_wedderburnRightProj`,
     `range_mul_conjTranspose_eq_range_mul_pinv`, `range_wedderburnLeftProj`,
     `ker_wedderburnLeftProj`, `range_wedderburnRightProj`, `ker_wedderburnRightProj`,
     `finrank_ker_wedderburnLeftProj`, `finrank_ker_wedderburnRightProj`, `range_genWedderburn`,
     and `counterexample_finrank_ker_wedderburnRightProj_ne` (noting $\dim \mathcal{N}(Q) = n - k$
     rather than $m - k$).
   - **Corollary 5.6**: `genWedderburn_mulVec_eq_on_ker_rightProj`.
   - **Lemma 5.7 (Ameli–Shadden)**: `genWedderburn_mul_pinv_mul_self`,
     `isOuterInverse_pinv_genWedderburn`, `pinv_mul_genWedderburn_mul_pinv`, and
     `counterexample_genWedderburn_mul_pinv_mul_ne_pinv` (noting $B A^+ B = B$ rather than
     $B A^+ B = A^+$).
   - **Lemma 5.8**: `genWedderburn_eq_of_sub_eq_proj_mul` and
     `genWedderburn_eq_of_range_sub_le_ker`.
3. **Section 6 (`wedd_decomp.tex`)**:
   - **Lemma 6.1**: `eq_mul_pinv_mul_of_rank_eq` and
     `pinv_eq_pinv_mul_mul_pinv_of_rank_eq`.
   - **Corollaries 6.2–6.3**: `wedd_decomp_projs`, `metaFactorization_of_rank_eq`, the sharp
     repairs `ker_wedderburnLeftProj_eq_ker_conjTranspose_of_rank_eq` and
     `range_wedderburnRightProj_eq_range_of_rank_eq`, and
     `counterexample_wedd_decomp_cor_ker_and_range`.
   - **Lemma 6.4**: the sharp converse meta-factorization
     `exists_wedderburn_of_metaFactorization` (with explicit hypotheses
     $\mathrm{rank}(P) = \mathrm{rank}(Q) = \mathrm{rank}(A)$) and
     `counterexample_metaFactorization_converse_without_rank`.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_03992

open Matrix

/-! ### Core Definitions -/

section CoreDefs

variable {R m n p q : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [Fintype n] [Fintype p] [Fintype q]

/-- The **generalized Wedderburn rank reduction** of `A` by `X` and `Y`
(`generalized_wedd.tex:3-5`),
$$B = A - (AX)(Y^*AX)^+(Y^*A).$$ -/
def genWedderburn (A : Matrix m n R) (X : Matrix n p R) (Y : Matrix m q R) : Matrix m n R :=
  A - (A * X) * (Yᴴ * A * X).pinv * (Yᴴ * A)

/-- Definitional expansion of `genWedderburn`. -/
theorem genWedderburn_def (A : Matrix m n R) (X : Matrix n p R) (Y : Matrix m q R) :
    genWedderburn A X Y = A - (A * X) * (Yᴴ * A * X).pinv * (Yᴴ * A) := by rfl

/-- The left oblique projection $P = (AX)(Y^*AX)^+Y^*$ associated with the generalized Wedderburn
rank reduction (`generalized_wedd.tex:53`). -/
def wedderburnLeftProj (A : Matrix m n R) (X : Matrix n p R) (Y : Matrix m q R) : Matrix m m R :=
  (A * X) * (Yᴴ * A * X).pinv * Yᴴ

/-- Definitional expansion of `wedderburnLeftProj`. -/
theorem wedderburnLeftProj_def (A : Matrix m n R) (X : Matrix n p R) (Y : Matrix m q R) :
    wedderburnLeftProj A X Y = (A * X) * (Yᴴ * A * X).pinv * Yᴴ := by rfl

/-- The right oblique projection $Q = X(Y^*AX)^+(Y^*A)$ associated with the generalized Wedderburn
rank reduction (`generalized_wedd.tex:54`). -/
def wedderburnRightProj (A : Matrix m n R) (X : Matrix n p R) (Y : Matrix m q R) : Matrix n n R :=
  X * (Yᴴ * A * X).pinv * (Yᴴ * A)

/-- Definitional expansion of `wedderburnRightProj`. -/
theorem wedderburnRightProj_def (A : Matrix m n R) (X : Matrix n p R) (Y : Matrix m q R) :
    wedderburnRightProj A X Y = X * (Yᴴ * A * X).pinv * (Yᴴ * A) := by rfl

end CoreDefs

/-! ### Section 5: Generalized Wedderburn Rank Reduction (`generalized_wedd.tex`) -/

section GeneralizedWedderburnReduction

variable {R m n p q : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [Fintype n] [Fintype p] [Fintype q]

omit [PartialOrder R] [StarRing R] [StarOrderedRing R] [Fintype m] in
private lemma eq_zero_of_rank_eq_zero {M : Matrix m n R} (hM : M.rank = 0) : M = 0 := by
  classical
  have hrange : LinearMap.range M.mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp hM
  refine Matrix.toLin'.injective (LinearMap.ext fun x ↦ ?_)
  rw [toLin'_apply, toLin'_apply, zero_mulVec]
  have hx : M *ᵥ x ∈ LinearMap.range M.mulVecLin := ⟨x, rfl⟩
  rw [hrange, Submodule.mem_bot] at hx
  exact hx

private lemma genWedderburn_mul_mul_pinv (A : Matrix m n R) (X : Matrix n p R) (Y : Matrix m q R) :
    genWedderburn A X Y * (X * (Yᴴ * A * X).pinv) = 0 := by
  rw [genWedderburn_def, Matrix.sub_mul]
  calc A * (X * (Yᴴ * A * X).pinv) -
        (A * X) * (Yᴴ * A * X).pinv * (Yᴴ * A) * (X * (Yᴴ * A * X).pinv)
      = (A * X) * (Yᴴ * A * X).pinv -
        (A * X) * ((Yᴴ * A * X).pinv * (Yᴴ * A * X) * (Yᴴ * A * X).pinv) := by
          simp only [Matrix.mul_assoc]
    _ = 0 := by rw [pinv_mul_self_mul_pinv, sub_self]

private lemma ker_mul_pinv_conjTranspose_mul_mul
    (A : Matrix m n R) (X : Matrix n p R) (Y : Matrix m q R) :
    LinearMap.ker (X * (Yᴴ * A * X).pinv).mulVecLin =
      LinearMap.ker (Yᴴ * A * X).pinv.mulVecLin := by
  ext y
  simp only [LinearMap.mem_ker, mulVecLin_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [← mulVec_mulVec, h, mulVec_zero]⟩
  have hmemKer : (Yᴴ * A * X).pinv *ᵥ y ∈ LinearMap.ker X.mulVecLin := by
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec]
    exact h
  have hmemRange : (Yᴴ * A * X).pinv *ᵥ y ∈ LinearMap.range Xᴴ.mulVecLin := by
    have h1 : (Yᴴ * A * X).pinv *ᵥ y ∈ LinearMap.range (Yᴴ * A * X).pinv.mulVecLin := ⟨y, rfl⟩
    rw [range_pinv] at h1
    have hle : LinearMap.range (Yᴴ * A * X)ᴴ.mulVecLin ≤ LinearMap.range Xᴴ.mulVecLin := by
      have hconj : (Yᴴ * A * X)ᴴ = Xᴴ * (Aᴴ * Y) := by
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [hconj, mulVecLin_mul]
      exact LinearMap.range_comp_le_range (Aᴴ * Y).mulVecLin Xᴴ.mulVecLin
    exact hle h1
  exact (isCompl_ker_mulVecLin_range_mulVecLin_conjTranspose X).disjoint.le_bot
    ⟨hmemKer, hmemRange⟩

/-- **Theorem 5.1, rank of $X(Y^*AX)^+$ (`generalized_wedd.tex:13-16`).**
Because $\mathcal{C}((Y^*AX)^+) = \mathcal{C}(X^*A^*Y) \subseteq \mathcal{C}(X^*)$ and
$\mathcal{C}(X^*) \cap \mathcal{N}(X) = \{0\}$, one has
$\mathrm{rank}(X(Y^*AX)^+) = \mathrm{rank}(Y^*AX)$. -/
theorem rank_mul_pinv_conjTranspose_mul_mul
    (A : Matrix m n R) (X : Matrix n p R) (Y : Matrix m q R) :
    (X * (Yᴴ * A * X).pinv).rank = (Yᴴ * A * X).rank := by
  have h1 := (X * (Yᴴ * A * X).pinv).mulVecLin.finrank_range_add_finrank_ker
  have h2 := (Yᴴ * A * X).pinv.mulVecLin.finrank_range_add_finrank_ker
  rw [ker_mul_pinv_conjTranspose_mul_mul A X Y] at h1
  change (X * (Yᴴ * A * X).pinv).rank +
      Module.finrank R (LinearMap.ker (Yᴴ * A * X).pinv.mulVecLin) =
      Module.finrank R (q → R) at h1
  change (Yᴴ * A * X).pinv.rank +
      Module.finrank R (LinearMap.ker (Yᴴ * A * X).pinv.mulVecLin) =
      Module.finrank R (q → R) at h2
  rw [rank_pinv] at h2
  omega

/-- **Theorem 5.1, disjointness step (`generalized_wedd.tex:17-25`).**
The null space of $A$ intersects the column space of $X(Y^*AX)^+$ trivially:
$$\mathcal{N}(A) \cap \mathcal{C}(X(Y^*AX)^+) = \{0\}.$$ -/
theorem disjoint_ker_range_mul_pinv
    (A : Matrix m n R) (X : Matrix n p R) (Y : Matrix m q R) :
    Disjoint (LinearMap.ker A.mulVecLin)
      (LinearMap.range (X * (Yᴴ * A * X).pinv).mulVecLin) := by
  rw [Submodule.disjoint_def]
  rintro x hx ⟨y, rfl⟩
  rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply] at hx
  rw [mulVecLin_apply]
  have hMy : ((Yᴴ * A * X) * (Yᴴ * A * X).pinv) *ᵥ y = 0 := by
    calc ((Yᴴ * A * X) * (Yᴴ * A * X).pinv) *ᵥ y
        = Yᴴ *ᵥ (A *ᵥ ((X * (Yᴴ * A * X).pinv) *ᵥ y)) := by
          simp only [Matrix.mul_assoc, mulVec_mulVec]
      _ = 0 := by rw [hx, mulVec_zero]
  have hyKer : y ∈ LinearMap.ker (Yᴴ * A * X).pinv.mulVecLin := by
    rw [ker_pinv, ← ker_mul_pinv]
    exact hMy
  rw [LinearMap.mem_ker, mulVecLin_apply] at hyKer
  rw [← mulVec_mulVec, hyKer, mulVec_zero]

/-- **Theorem 5.1, null-space decomposition (`generalized_wedd.tex:25-30`).**
For $B = A - (AX)(Y^*AX)^+(Y^*A)$,
$$\mathcal{N}(B) = \mathcal{N}(A) \oplus \mathcal{C}(X(Y^*AX)^+).$$ -/
theorem ker_genWedderburn (A : Matrix m n R) (X : Matrix n p R) (Y : Matrix m q R) :
    LinearMap.ker (genWedderburn A X Y).mulVecLin =
      LinearMap.ker A.mulVecLin ⊔ LinearMap.range (X * (Yᴴ * A * X).pinv).mulVecLin := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · intro x hx
    rw [LinearMap.mem_ker, mulVecLin_apply, genWedderburn_def, sub_mulVec, sub_eq_zero] at hx
    let w : n → R := (X * (Yᴴ * A * X).pinv) *ᵥ ((Yᴴ * A) *ᵥ x)
    have hAw : A *ᵥ (x - w) = 0 := by
      rw [mulVec_sub]
      have h1 : A *ᵥ w = ((A * X) * (Yᴴ * A * X).pinv * (Yᴴ * A)) *ᵥ x := by
        dsimp [w]
        simp only [Matrix.mul_assoc, mulVec_mulVec]
      rw [h1, ← hx, sub_self]
    have h1 : x - w ∈ LinearMap.ker A.mulVecLin := hAw
    have h2 : w ∈ LinearMap.range (X * (Yᴴ * A * X).pinv).mulVecLin := ⟨(Yᴴ * A) *ᵥ x, rfl⟩
    simpa only [sub_add_cancel] using Submodule.add_mem_sup h1 h2
  · intro x hx
    rw [LinearMap.mem_ker, mulVecLin_apply] at hx ⊢
    rw [genWedderburn_def, sub_mulVec, hx]
    have h0 : ((A * X) * (Yᴴ * A * X).pinv * (Yᴴ * A)) *ᵥ x =
        ((A * X) * (Yᴴ * A * X).pinv * Yᴴ) *ᵥ (A *ᵥ x) := by
      simp only [Matrix.mul_assoc, mulVec_mulVec]
    rw [h0, hx, mulVec_zero, sub_self]
  · rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec,
      genWedderburn_mul_mul_pinv, zero_mulVec]

/-- **Theorem 5.1 (`\label{thm:gen_wedd}`, `generalized_wedd.tex:3-30`, generalized Wedderburn
rank reduction formula).**
For any matrices $A \in R^{m \times n}$, $X \in R^{n \times p}$, and $Y \in R^{m \times q}$,
$$\mathrm{rank}(Y^*AX) \le \mathrm{rank}(A) \quad\text{and}\quad
  \mathrm{rank}\bigl(A - (AX)(Y^*AX)^+(Y^*A)\bigr) = \mathrm{rank}(A) - \mathrm{rank}(Y^*AX).$$ -/
theorem rank_genWedderburn (A : Matrix m n R) (X : Matrix n p R) (Y : Matrix m q R) :
    (Yᴴ * A * X).rank ≤ A.rank ∧
      (genWedderburn A X Y).rank = A.rank - (Yᴴ * A * X).rank := by
  have hle : (Yᴴ * A * X).rank ≤ A.rank :=
    (rank_mul_le_left (Yᴴ * A) X).trans (rank_mul_le_right Yᴴ A)
  have hdisj := disjoint_ker_range_mul_pinv A X Y
  have hker := ker_genWedderburn A X Y
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.ker A.mulVecLin) (LinearMap.range (X * (Yᴴ * A * X).pinv).mulVecLin)
  rw [hdisj.eq_bot, finrank_bot, add_zero, ← hker] at hsup
  have h1 := (genWedderburn A X Y).mulVecLin.finrank_range_add_finrank_ker
  have h2 := A.mulVecLin.finrank_range_add_finrank_ker
  have hr := rank_mul_pinv_conjTranspose_mul_mul A X Y
  change (genWedderburn A X Y).rank +
      Module.finrank R (LinearMap.ker (genWedderburn A X Y).mulVecLin) =
      Module.finrank R (n → R) at h1
  change A.rank + Module.finrank R (LinearMap.ker A.mulVecLin) =
      Module.finrank R (n → R) at h2
  change Module.finrank R (LinearMap.range (X * (Yᴴ * A * X).pinv).mulVecLin) =
      (Yᴴ * A * X).rank at hr
  exact ⟨hle, by omega⟩

/-- **Theorem 5.1 (`\label{thm:gen_wedd}`, `generalized_wedd.tex:4-5`), explicit-rank form.**
If $\mathrm{rank}(Y^*AX) = k$, then
$\mathrm{rank}(A - (AX)(Y^*AX)^+(Y^*A)) = \mathrm{rank}(A) - k$. -/
theorem rank_genWedderburn_eq_sub {A : Matrix m n R} {X : Matrix n p R} {Y : Matrix m q R}
    {k : ℕ} (hk : (Yᴴ * A * X).rank = k) :
    (genWedderburn A X Y).rank = A.rank - k := by
  rw [← hk]
  exact (rank_genWedderburn A X Y).2

/-- **Corollary 5.2, rank part (`generalized_wedd.tex:34-35`).**
For any matrix $A \in R^{m \times n}$, $\mathrm{rank}(A^* A A^*) = \mathrm{rank}(A)$. -/
theorem rank_conjTranspose_mul_self_mul_conjTranspose (A : Matrix m n R) :
    (Aᴴ * A * Aᴴ).rank = A.rank := by
  have hrange : LinearMap.range (Aᴴ * A * Aᴴ).mulVecLin =
      LinearMap.range (Aᴴ * A).mulVecLin :=
    range_mulVecLin_mul_mul_conjTranspose Aᴴ A
  have hr1 : (Aᴴ * A * Aᴴ).rank = (Aᴴ * A).rank := by
    change Module.finrank R (LinearMap.range (Aᴴ * A * Aᴴ).mulVecLin) =
      Module.finrank R (LinearMap.range (Aᴴ * A).mulVecLin)
    rw [hrange]
  have hker : LinearMap.ker (Aᴴ * A).mulVecLin = LinearMap.ker A.mulVecLin :=
    ker_mulVecLin_conjTranspose_mul_self A
  have h1 := (Aᴴ * A).mulVecLin.finrank_range_add_finrank_ker
  have h2 := A.mulVecLin.finrank_range_add_finrank_ker
  rw [hker] at h1
  change (Aᴴ * A).rank + Module.finrank R (LinearMap.ker A.mulVecLin) =
    Module.finrank R (n → R) at h1
  change A.rank + Module.finrank R (LinearMap.ker A.mulVecLin) =
    Module.finrank R (n → R) at h2
  omega

/-- **Corollary 5.2 (`generalized_wedd.tex:34-37`).**
For any matrix $A \in R^{m \times n}$,
$$A = (AA^*)(A^*AA^*)^+(A^*A).$$ -/
theorem self_eq_mul_conjTranspose_mul_pinv_mul_conjTranspose_mul (A : Matrix m n R) :
    A = (A * Aᴴ) * (Aᴴ * A * Aᴴ).pinv * (Aᴴ * A) := by
  have hrank : (genWedderburn A Aᴴ A).rank = 0 := by
    rw [(rank_genWedderburn A Aᴴ A).2, rank_conjTranspose_mul_self_mul_conjTranspose, Nat.sub_self]
  have h0 : genWedderburn A Aᴴ A = 0 := eq_zero_of_rank_eq_zero hrank
  rw [genWedderburn_def] at h0
  exact sub_eq_zero.mp h0

/-- **Lemma 5.3 (`generalized_wedd.tex:38-44`).**
If $A \in R^{m \times m}$ is idempotent ($A^2 = A$), then its generalized Wedderburn reduction
$B = A - (AX)(Y^*AX)^+(Y^*A)$ is also idempotent ($B^2 = B$). -/
theorem isIdempotentElem_genWedderburn {A : Matrix m m R} (hA : IsIdempotentElem A)
    (X : Matrix m p R) (Y : Matrix m q R) :
    IsIdempotentElem (genWedderburn A X Y) := by
  rw [IsIdempotentElem, genWedderburn_def]
  let T : Matrix m m R := (A * X) * (Yᴴ * A * X).pinv * (Yᴴ * A)
  have hA2 : A * A = A := hA
  have hAT : A * T = T := by
    dsimp [T]
    calc A * ((A * X) * (Yᴴ * A * X).pinv * (Yᴴ * A))
        = ((A * A) * X) * (Yᴴ * A * X).pinv * (Yᴴ * A) := by simp only [Matrix.mul_assoc]
      _ = (A * X) * (Yᴴ * A * X).pinv * (Yᴴ * A) := by rw [hA2]
  have hTA : T * A = T := by
    dsimp [T]
    calc (A * X) * (Yᴴ * A * X).pinv * (Yᴴ * A) * A
        = (A * X) * (Yᴴ * A * X).pinv * (Yᴴ * (A * A)) := by simp only [Matrix.mul_assoc]
      _ = (A * X) * (Yᴴ * A * X).pinv * (Yᴴ * A) := by rw [hA2]
  have hTT : T * T = T := by
    dsimp [T]
    calc ((A * X) * (Yᴴ * A * X).pinv * (Yᴴ * A)) *
          ((A * X) * (Yᴴ * A * X).pinv * (Yᴴ * A))
        = (A * X) * ((Yᴴ * A * X).pinv * (Yᴴ * (A * A) * X) * (Yᴴ * A * X).pinv) *
          (Yᴴ * A) := by simp only [Matrix.mul_assoc]
      _ = (A * X) * ((Yᴴ * A * X).pinv * (Yᴴ * A * X) * (Yᴴ * A * X).pinv) * (Yᴴ * A) := by
          rw [hA2]
      _ = (A * X) * (Yᴴ * A * X).pinv * (Yᴴ * A) := by rw [pinv_mul_self_mul_pinv]
  change (A - T) * (A - T) = A - T
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hA2, hAT, hTA, hTT]
  abel

/-- **Corollary 5.4, part 1 (`\label{cor:red_of_As}`, `generalized_wedd.tex:45-46`).**
The conjugate transpose of the generalized Wedderburn reduction of $A$ by $(X, Y)$ is the
generalized Wedderburn reduction of $A^*$ by $(Y, X)$. -/
theorem genWedderburn_conjTranspose (A : Matrix m n R) (X : Matrix n p R) (Y : Matrix m q R) :
    (genWedderburn A X Y)ᴴ = genWedderburn Aᴴ Y X := by
  rw [genWedderburn_def, genWedderburn_def, conjTranspose_sub]
  congr 1
  calc ((A * X) * (Yᴴ * A * X).pinv * (Yᴴ * A))ᴴ
      = (Yᴴ * A)ᴴ * (Yᴴ * A * X).pinvᴴ * (A * X)ᴴ := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = (Yᴴ * A)ᴴ * (Yᴴ * A * X)ᴴ.pinv * (A * X)ᴴ := by rw [← pinv_conjTranspose]
    _ = (Aᴴ * Y) * (Xᴴ * Aᴴ * Y).pinv * (Xᴴ * Aᴴ) := by
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- Characterization of when the generalized Wedderburn reduction of a Hermitian matrix `A` is
Hermitian: precisely when the subtracted rank-reduction term $(AX)(Y^*AX)^+(Y^*A)$ is Hermitian. -/
theorem isHermitian_genWedderburn_iff {A : Matrix m m R} (hA : A.IsHermitian)
    (X : Matrix m p R) (Y : Matrix m q R) :
    (genWedderburn A X Y).IsHermitian ↔
      ((A * X) * (Yᴴ * A * X).pinv * (Yᴴ * A)).IsHermitian := by
  rw [IsHermitian, IsHermitian, genWedderburn_def, conjTranspose_sub, hA.eq]
  exact sub_right_inj

/-- Exact characterization of when the generalized Wedderburn reduction of an orthogonal
projection `A` is an orthogonal projection (`generalized_wedd.tex:46`). -/
theorem isOrthProjection_genWedderburn_iff {A : Matrix m m R} (hA : IsOrthProjection A)
    (X : Matrix m p R) (Y : Matrix m q R) :
    IsOrthProjection (genWedderburn A X Y) ↔
      ((A * X) * (Yᴴ * A * X).pinv * (Yᴴ * A)).IsHermitian := by
  rw [isOrthProjection_iff, isHermitian_genWedderburn_iff hA.isHermitian]
  exact and_iff_right (isIdempotentElem_genWedderburn hA.isIdempotentElem X Y)

/-- **Corollary 5.4, part 2 (sharp repair, `generalized_wedd.tex:46`).**
A symmetric generalized Wedderburn reduction (with $Y = X$) of an orthogonal projection $A$ is
again an orthogonal projection. -/
theorem isOrthProjection_genWedderburn_of_eq {A : Matrix m m R} (hA : IsOrthProjection A)
    (X : Matrix m p R) :
    IsOrthProjection (genWedderburn A X X) := by
  refine ⟨isIdempotentElem_genWedderburn hA.isIdempotentElem X X, ?_⟩
  rw [IsHermitian, genWedderburn_conjTranspose, hA.isHermitian.eq]

/-- **Counterexample to the unguarded statement in Corollary 5.4 (`generalized_wedd.tex:46`).**
When $X \neq Y$, the generalized Wedderburn reduction of the orthogonal projection $A = I_2$ by
$X = [1, 0]^T$ and $Y = [1, 1]^T$ is idempotent but not Hermitian, hence not an orthogonal
projection. -/
theorem counterexample_orthProjection_genWedderburn_not_hermitian :
    let A : Matrix (Fin 2) (Fin 2) R := 1
    let X : Matrix (Fin 2) (Fin 1) R := Matrix.of ![![1], ![0]]
    let Y : Matrix (Fin 2) (Fin 1) R := Matrix.of ![![1], ![1]]
    IsOrthProjection A ∧ ¬ (genWedderburn A X Y).IsHermitian ∧
      ¬ IsOrthProjection (genWedderburn A X Y) := by
  intro A X Y
  have hA : IsOrthProjection A := ⟨Matrix.mul_one 1, Matrix.isHermitian_one⟩
  have hM : Yᴴ * A * X = (1 : Matrix (Fin 1) (Fin 1) R) := by
    ext i j
    fin_cases i; fin_cases j
    simp [A, X, Y, Matrix.mul_apply, Fin.sum_univ_two]
  let B : Matrix (Fin 2) (Fin 2) R := 1 - X * Yᴴ
  have hB : genWedderburn A X Y = B := by
    rw [genWedderburn_def, hM, pinv_one]
    simp [A, B]
  have hnotH : ¬ (genWedderburn A X Y).IsHermitian := by
    intro hH
    have hEntry := congrFun (congrFun hH.eq 1) 0
    rw [hB] at hEntry
    have hL : Bᴴ 1 0 = -(1 : R) := by
      change star ((1 : Matrix (Fin 2) (Fin 2) R) 0 1 - (X * Yᴴ) 0 1) = -(1 : R)
      rw [Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_one]
      simp [X, Y]
    have hR : B 1 0 = (0 : R) := by
      change (1 : Matrix (Fin 2) (Fin 2) R) 1 0 - (X * Yᴴ) 1 0 = (0 : R)
      rw [Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_one]
      simp [X, Y]
    rw [hL, hR] at hEntry
    exact one_ne_zero (neg_eq_zero.mp hEntry)
  exact ⟨hA, hnotH, fun h ↦ hnotH h.isHermitian⟩

/-- **Lemma 5.5, left factorization (`generalized_wedd.tex:52`).**
$B = A - PA$ where $P = (AX)(Y^*AX)^+Y^*$. -/
theorem genWedderburn_eq_sub_leftProj_mul (A : Matrix m n R) (X : Matrix n p R)
    (Y : Matrix m q R) :
    genWedderburn A X Y = A - wedderburnLeftProj A X Y * A := by
  rw [genWedderburn_def, wedderburnLeftProj_def]
  simp only [Matrix.mul_assoc]

/-- **Lemma 5.5, left projection form (`generalized_wedd.tex:52`).**
$B = (I - P)A$ where $P = (AX)(Y^*AX)^+Y^*$. -/
theorem genWedderburn_eq_one_sub_leftProj_mul [DecidableEq m] (A : Matrix m n R)
    (X : Matrix n p R) (Y : Matrix m q R) :
    genWedderburn A X Y = (1 - wedderburnLeftProj A X Y) * A := by
  rw [genWedderburn_eq_sub_leftProj_mul, Matrix.sub_mul, Matrix.one_mul]

/-- **Lemma 5.5, right factorization (`generalized_wedd.tex:52`).**
$B = A - AQ$ where $Q = X(Y^*AX)^+(Y^*A)$. -/
theorem genWedderburn_eq_sub_mul_rightProj (A : Matrix m n R) (X : Matrix n p R)
    (Y : Matrix m q R) :
    genWedderburn A X Y = A - A * wedderburnRightProj A X Y := by
  rw [genWedderburn_def, wedderburnRightProj_def]
  simp only [Matrix.mul_assoc]

/-- **Lemma 5.5, right projection form (`generalized_wedd.tex:52`).**
$B = A(I - Q)$ where $Q = X(Y^*AX)^+(Y^*A)$. -/
theorem genWedderburn_eq_mul_one_sub_rightProj [DecidableEq n] (A : Matrix m n R)
    (X : Matrix n p R) (Y : Matrix m q R) :
    genWedderburn A X Y = A * (1 - wedderburnRightProj A X Y) := by
  rw [genWedderburn_eq_sub_mul_rightProj, Matrix.mul_sub, Matrix.mul_one]

/-- **Lemma 5.5, idempotence of $P$ (`generalized_wedd.tex:53`).** -/
theorem isIdempotentElem_wedderburnLeftProj (A : Matrix m n R) (X : Matrix n p R)
    (Y : Matrix m q R) :
    IsIdempotentElem (wedderburnLeftProj A X Y) := by
  rw [IsIdempotentElem, wedderburnLeftProj_def]
  calc ((A * X) * (Yᴴ * A * X).pinv * Yᴴ) * ((A * X) * (Yᴴ * A * X).pinv * Yᴴ)
      = (A * X) * ((Yᴴ * A * X).pinv * (Yᴴ * A * X) * (Yᴴ * A * X).pinv) * Yᴴ := by
        simp only [Matrix.mul_assoc]
    _ = (A * X) * (Yᴴ * A * X).pinv * Yᴴ := by rw [pinv_mul_self_mul_pinv]

/-- **Lemma 5.5, idempotence of $Q$ (`generalized_wedd.tex:54`).** -/
theorem isIdempotentElem_wedderburnRightProj (A : Matrix m n R) (X : Matrix n p R)
    (Y : Matrix m q R) :
    IsIdempotentElem (wedderburnRightProj A X Y) := by
  rw [IsIdempotentElem, wedderburnRightProj_def]
  calc (X * (Yᴴ * A * X).pinv * (Yᴴ * A)) * (X * (Yᴴ * A * X).pinv * (Yᴴ * A))
      = X * ((Yᴴ * A * X).pinv * (Yᴴ * A * X) * (Yᴴ * A * X).pinv) * (Yᴴ * A) := by
        simp only [Matrix.mul_assoc]
    _ = X * (Yᴴ * A * X).pinv * (Yᴴ * A) := by rw [pinv_mul_self_mul_pinv]

/-- **Lemma 5.5, rank of $P$ (`generalized_wedd.tex:53, 57`).**
$\mathrm{rank}(P) = \mathrm{rank}(Y^*AX)$. -/
theorem rank_wedderburnLeftProj (A : Matrix m n R) (X : Matrix n p R) (Y : Matrix m q R) :
    (wedderburnLeftProj A X Y).rank = (Yᴴ * A * X).rank := by
  refine le_antisymm ?_ ?_
  · rw [wedderburnLeftProj_def]
    calc ((A * X) * (Yᴴ * A * X).pinv * Yᴴ).rank
        ≤ ((A * X) * (Yᴴ * A * X).pinv).rank := rank_mul_le_left _ _
      _ ≤ (Yᴴ * A * X).pinv.rank := rank_mul_le_right _ _
      _ = (Yᴴ * A * X).rank := rank_pinv _
  · have hM : Yᴴ * wedderburnLeftProj A X Y * (A * X) = Yᴴ * A * X := by
      rw [wedderburnLeftProj_def]
      calc Yᴴ * ((A * X) * (Yᴴ * A * X).pinv * Yᴴ) * (A * X)
          = (Yᴴ * A * X) * (Yᴴ * A * X).pinv * (Yᴴ * A * X) := by
            simp only [Matrix.mul_assoc]
        _ = Yᴴ * A * X := mul_pinv_mul_self _
    calc (Yᴴ * A * X).rank
        = (Yᴴ * wedderburnLeftProj A X Y * (A * X)).rank := by rw [hM]
      _ ≤ (Yᴴ * wedderburnLeftProj A X Y).rank := rank_mul_le_left _ _
      _ ≤ (wedderburnLeftProj A X Y).rank := rank_mul_le_right _ _

/-- **Lemma 5.5, rank of $Q$ (`generalized_wedd.tex:54, 57`).**
$\mathrm{rank}(Q) = \mathrm{rank}(Y^*AX)$. -/
theorem rank_wedderburnRightProj (A : Matrix m n R) (X : Matrix n p R) (Y : Matrix m q R) :
    (wedderburnRightProj A X Y).rank = (Yᴴ * A * X).rank := by
  refine le_antisymm ?_ ?_
  · rw [wedderburnRightProj_def]
    calc (X * (Yᴴ * A * X).pinv * (Yᴴ * A)).rank
        ≤ (X * (Yᴴ * A * X).pinv).rank := rank_mul_le_left _ _
      _ ≤ (Yᴴ * A * X).pinv.rank := rank_mul_le_right _ _
      _ = (Yᴴ * A * X).rank := rank_pinv _
  · have hM : (Yᴴ * A) * wedderburnRightProj A X Y * X = Yᴴ * A * X := by
      rw [wedderburnRightProj_def]
      calc (Yᴴ * A) * (X * (Yᴴ * A * X).pinv * (Yᴴ * A)) * X
          = (Yᴴ * A * X) * (Yᴴ * A * X).pinv * (Yᴴ * A * X) := by
            simp only [Matrix.mul_assoc]
        _ = Yᴴ * A * X := mul_pinv_mul_self _
    calc (Yᴴ * A * X).rank
        = ((Yᴴ * A) * wedderburnRightProj A X Y * X).rank := by rw [hM]
      _ ≤ ((Yᴴ * A) * wedderburnRightProj A X Y).rank := rank_mul_le_left _ _
      _ ≤ (wedderburnRightProj A X Y).rank := rank_mul_le_right _ _

/-- **Lemma 5.5, range identity (`generalized_wedd.tex:62`).**
$\mathcal{C}(AXX^*A^*Y) = \mathcal{C}(AX(Y^*AX)^+)$. -/
theorem range_mul_conjTranspose_eq_range_mul_pinv (A : Matrix m n R) (X : Matrix n p R)
    (Y : Matrix m q R) :
    LinearMap.range (A * X * Xᴴ * Aᴴ * Y).mulVecLin =
      LinearMap.range (A * X * (Yᴴ * A * X).pinv).mulVecLin := by
  have h1 : A * X * Xᴴ * Aᴴ * Y = (A * X) * (Yᴴ * A * X)ᴴ := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [h1, mulVecLin_mul (A * X), mulVecLin_mul (A * X), LinearMap.range_comp,
    LinearMap.range_comp, range_pinv]

/-- **Lemma 5.5, column space of $P$ (`generalized_wedd.tex:53`).**
$\mathcal{C}(P) = \mathcal{C}(AXX^*A^*Y)$. -/
theorem range_wedderburnLeftProj (A : Matrix m n R) (X : Matrix n p R) (Y : Matrix m q R) :
    LinearMap.range (wedderburnLeftProj A X Y).mulVecLin =
      LinearMap.range (A * X * Xᴴ * Aᴴ * Y).mulVecLin := by
  rw [range_mul_conjTranspose_eq_range_mul_pinv, wedderburnLeftProj_def]
  refine range_mulVecLin_mul_eq_of_rank_eq (le_antisymm (rank_mul_le_left _ _) ?_)
  calc ((A * X) * (Yᴴ * A * X).pinv).rank
      ≤ (Yᴴ * A * X).pinv.rank := rank_mul_le_right _ _
    _ = (Yᴴ * A * X).rank := rank_pinv _
    _ = ((A * X) * (Yᴴ * A * X).pinv * Yᴴ).rank := (rank_wedderburnLeftProj A X Y).symm

/-- **Lemma 5.5, null space of $P$ (`generalized_wedd.tex:53`).**
$\mathcal{N}(P) = \mathcal{N}(X^*A^*YY^*)$. -/
theorem ker_wedderburnLeftProj (A : Matrix m n R) (X : Matrix n p R) (Y : Matrix m q R) :
    LinearMap.ker (wedderburnLeftProj A X Y).mulVecLin =
      LinearMap.ker (Xᴴ * Aᴴ * Y * Yᴴ).mulVecLin := by
  have hPeq : wedderburnLeftProj A X Y = (A * X) * ((Yᴴ * A * X).pinv * Yᴴ) := by
    rw [wedderburnLeftProj_def, Matrix.mul_assoc]
  have hrank : ((A * X) * ((Yᴴ * A * X).pinv * Yᴴ)).rank = ((Yᴴ * A * X).pinv * Yᴴ).rank := by
    refine le_antisymm (rank_mul_le_right _ _) ?_
    calc ((Yᴴ * A * X).pinv * Yᴴ).rank
        ≤ (Yᴴ * A * X).pinv.rank := rank_mul_le_left _ _
      _ = (Yᴴ * A * X).rank := rank_pinv _
      _ = ((A * X) * ((Yᴴ * A * X).pinv * Yᴴ)).rank := by
          rw [← hPeq, rank_wedderburnLeftProj]
  rw [hPeq, ker_mulVecLin_mul_eq_of_rank_eq hrank]
  ext v
  simp only [LinearMap.mem_ker, mulVecLin_apply]
  have hMconj : Xᴴ * Aᴴ * Y * Yᴴ = (Yᴴ * A * X)ᴴ * Yᴴ := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [hMconj, ← mulVec_mulVec, ← mulVec_mulVec]
  change Yᴴ *ᵥ v ∈ LinearMap.ker (Yᴴ * A * X).pinv.mulVecLin ↔
    Yᴴ *ᵥ v ∈ LinearMap.ker (Yᴴ * A * X)ᴴ.mulVecLin
  rw [ker_pinv]

/-- **Lemma 5.5, column space of $Q$ (`generalized_wedd.tex:54`).**
$\mathcal{C}(Q) = \mathcal{C}(XX^*A^*Y)$. -/
theorem range_wedderburnRightProj (A : Matrix m n R) (X : Matrix n p R) (Y : Matrix m q R) :
    LinearMap.range (wedderburnRightProj A X Y).mulVecLin =
      LinearMap.range (X * Xᴴ * Aᴴ * Y).mulVecLin := by
  have hrank : (X * (Yᴴ * A * X).pinv * (Yᴴ * A)).rank = (X * (Yᴴ * A * X).pinv).rank := by
    rw [← wedderburnRightProj_def, rank_wedderburnRightProj, rank_mul_pinv_conjTranspose_mul_mul]
  rw [wedderburnRightProj_def, range_mulVecLin_mul_eq_of_rank_eq hrank]
  have h1 : X * Xᴴ * Aᴴ * Y = X * (Yᴴ * A * X)ᴴ := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [h1, mulVecLin_mul X, mulVecLin_mul X, LinearMap.range_comp, LinearMap.range_comp,
    range_pinv]

/-- **Lemma 5.5, null space of $Q$ (`generalized_wedd.tex:54`).**
$\mathcal{N}(Q) = \mathcal{N}(X^*A^*YY^*A)$. -/
theorem ker_wedderburnRightProj (A : Matrix m n R) (X : Matrix n p R) (Y : Matrix m q R) :
    LinearMap.ker (wedderburnRightProj A X Y).mulVecLin =
      LinearMap.ker (Xᴴ * Aᴴ * Y * Yᴴ * A).mulVecLin := by
  have hQeq : wedderburnRightProj A X Y = X * ((Yᴴ * A * X).pinv * (Yᴴ * A)) := by
    rw [wedderburnRightProj_def, Matrix.mul_assoc]
  have hrank : (X * ((Yᴴ * A * X).pinv * (Yᴴ * A))).rank =
      ((Yᴴ * A * X).pinv * (Yᴴ * A)).rank := by
    refine le_antisymm (rank_mul_le_right _ _) ?_
    calc ((Yᴴ * A * X).pinv * (Yᴴ * A)).rank
        ≤ (Yᴴ * A * X).pinv.rank := rank_mul_le_left _ _
      _ = (Yᴴ * A * X).rank := rank_pinv _
      _ = (X * ((Yᴴ * A * X).pinv * (Yᴴ * A))).rank := by
          rw [← hQeq, rank_wedderburnRightProj]
  rw [hQeq, ker_mulVecLin_mul_eq_of_rank_eq hrank]
  ext v
  simp only [LinearMap.mem_ker, mulVecLin_apply]
  have hMconj : Xᴴ * Aᴴ * Y * Yᴴ * A = (Yᴴ * A * X)ᴴ * (Yᴴ * A) := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [hMconj, ← mulVec_mulVec v (Yᴴ * A * X).pinv (Yᴴ * A),
    ← mulVec_mulVec v (Yᴴ * A * X)ᴴ (Yᴴ * A)]
  change (Yᴴ * A) *ᵥ v ∈ LinearMap.ker (Yᴴ * A * X).pinv.mulVecLin ↔
    (Yᴴ * A) *ᵥ v ∈ LinearMap.ker (Yᴴ * A * X)ᴴ.mulVecLin
  rw [ker_pinv]

/-- **Lemma 5.5, nullity of $P$ (`generalized_wedd.tex:57`).**
$\dim \mathcal{N}(P) = m - \mathrm{rank}(Y^*AX)$. -/
theorem finrank_ker_wedderburnLeftProj (A : Matrix m n R) (X : Matrix n p R) (Y : Matrix m q R) :
    Module.finrank R (LinearMap.ker (wedderburnLeftProj A X Y).mulVecLin) =
      Fintype.card m - (Yᴴ * A * X).rank := by
  have h := (wedderburnLeftProj A X Y).mulVecLin.finrank_range_add_finrank_ker
  change (wedderburnLeftProj A X Y).rank +
      Module.finrank R (LinearMap.ker (wedderburnLeftProj A X Y).mulVecLin) =
      Module.finrank R (m → R) at h
  rw [rank_wedderburnLeftProj, Module.finrank_pi] at h
  omega

/-- **Lemma 5.5, nullity of $Q$ (sharp repair, `generalized_wedd.tex:57`).**
Since $Q \in R^{n \times n}$, its nullity is $\dim \mathcal{N}(Q) = n - \mathrm{rank}(Y^*AX)$
(rather than $m - \mathrm{rank}(Y^*AX)$ as misprinted in `generalized_wedd.tex:57`). -/
theorem finrank_ker_wedderburnRightProj (A : Matrix m n R) (X : Matrix n p R) (Y : Matrix m q R) :
    Module.finrank R (LinearMap.ker (wedderburnRightProj A X Y).mulVecLin) =
      Fintype.card n - (Yᴴ * A * X).rank := by
  have h := (wedderburnRightProj A X Y).mulVecLin.finrank_range_add_finrank_ker
  change (wedderburnRightProj A X Y).rank +
      Module.finrank R (LinearMap.ker (wedderburnRightProj A X Y).mulVecLin) =
      Module.finrank R (n → R) at h
  rw [rank_wedderburnRightProj, Module.finrank_pi] at h
  omega

/-- **Counterexample to the printed nullity formula $\dim \mathcal{N}(Q) = m - k$ in Lemma 5.5
(`generalized_wedd.tex:57`).**
For the $1 \times 2$ matrix $A = [1, 0]$, $X = [1, 0]^T$, $Y = [1]$, one has $k = 1$,
$\dim \mathcal{N}(Q) = 2 - 1 = 1$, whereas $m - k = 1 - 1 = 0$. -/
theorem counterexample_finrank_ker_wedderburnRightProj_ne :
    let A : Matrix (Fin 1) (Fin 2) R := Matrix.of ![![1, 0]]
    let X : Matrix (Fin 2) (Fin 1) R := Matrix.of ![![1], ![0]]
    let Y : Matrix (Fin 1) (Fin 1) R := 1
    (Yᴴ * A * X).rank = 1 ∧
      Module.finrank R (LinearMap.ker (wedderburnRightProj A X Y).mulVecLin) = 1 ∧
      Module.finrank R (LinearMap.ker (wedderburnRightProj A X Y).mulVecLin) ≠
        Fintype.card (Fin 1) - (Yᴴ * A * X).rank := by
  intro A X Y
  have hM : Yᴴ * A * X = (1 : Matrix (Fin 1) (Fin 1) R) := by
    ext i j
    fin_cases i; fin_cases j
    simp [A, X, Y, Matrix.mul_apply, Fin.sum_univ_two]
  have hr : (Yᴴ * A * X).rank = 1 := by
    rw [hM, rank_one, Fintype.card_fin]
  have hker : Module.finrank R (LinearMap.ker (wedderburnRightProj A X Y).mulVecLin) = 1 := by
    rw [finrank_ker_wedderburnRightProj, hr, Fintype.card_fin]
  exact ⟨hr, hker, by rw [hker, hr, Fintype.card_fin]; decide⟩

/-- **Lemma 5.5, column space of $B$ (`generalized_wedd.tex:59, 66-69`).**
$$\mathcal{C}(B) = \mathcal{C}(A) \cap \mathcal{N}\bigl((Y^*AX)^+Y^*\bigr).$$ -/
theorem range_genWedderburn (A : Matrix m n R) (X : Matrix n p R) (Y : Matrix m q R) :
    LinearMap.range (genWedderburn A X Y).mulVecLin =
      LinearMap.range A.mulVecLin ⊓
        LinearMap.ker ((Yᴴ * A * X).pinv * Yᴴ).mulVecLin := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    refine ⟨?_, ?_⟩
    · refine ⟨x - wedderburnRightProj A X Y *ᵥ x, ?_⟩
      rw [mulVecLin_apply, mulVecLin_apply, genWedderburn_eq_sub_mul_rightProj,
        sub_mulVec, mulVec_sub, mulVec_mulVec]
    · rw [SetLike.mem_coe, LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec]
      have h0 : ((Yᴴ * A * X).pinv * Yᴴ) * genWedderburn A X Y = 0 := by
        rw [genWedderburn_def, Matrix.mul_sub]
        calc ((Yᴴ * A * X).pinv * Yᴴ) * A -
              ((Yᴴ * A * X).pinv * Yᴴ) * ((A * X) * (Yᴴ * A * X).pinv * (Yᴴ * A))
            = (Yᴴ * A * X).pinv * (Yᴴ * A) -
              ((Yᴴ * A * X).pinv * (Yᴴ * A * X) * (Yᴴ * A * X).pinv) * (Yᴴ * A) := by
              simp only [Matrix.mul_assoc]
          _ = 0 := by rw [pinv_mul_self_mul_pinv, sub_self]
      rw [h0, zero_mulVec]
  · rintro y ⟨⟨x, rfl⟩, hyKer⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply] at hyKer
    refine ⟨x, ?_⟩
    rw [mulVecLin_apply, mulVecLin_apply, genWedderburn_def, sub_mulVec]
    have h1 : ((A * X) * (Yᴴ * A * X).pinv * (Yᴴ * A)) *ᵥ x =
        (A * X) *ᵥ (((Yᴴ * A * X).pinv * Yᴴ) *ᵥ (A *ᵥ x)) := by
      simp only [Matrix.mul_assoc, mulVec_mulVec]
    rw [h1, hyKer, mulVec_zero, sub_zero]

/-- **Corollary 5.6 (`generalized_wedd.tex:72-75`).**
The matrix $A$ and its generalized Wedderburn reduction $B$ agree as linear maps on
$\mathcal{C}(I - Q) = \mathcal{N}(Q) = \mathcal{N}(X^*A^*YY^*A)$. -/
theorem genWedderburn_mulVec_eq_on_ker_rightProj [DecidableEq n] (A : Matrix m n R)
    (X : Matrix n p R) (Y : Matrix m q R) :
    LinearMap.range (1 - wedderburnRightProj A X Y).mulVecLin =
        LinearMap.ker (wedderburnRightProj A X Y).mulVecLin ∧
      LinearMap.ker (wedderburnRightProj A X Y).mulVecLin =
        LinearMap.ker (Xᴴ * Aᴴ * Y * Yᴴ * A).mulVecLin ∧
      ∀ v ∈ LinearMap.ker (wedderburnRightProj A X Y).mulVecLin,
        genWedderburn A X Y *ᵥ v = A *ᵥ v := by
  have hQ2 : wedderburnRightProj A X Y * wedderburnRightProj A X Y =
      wedderburnRightProj A X Y := isIdempotentElem_wedderburnRightProj A X Y
  refine ⟨le_antisymm ?_ ?_, ker_wedderburnRightProj A X Y, fun v hv ↦ ?_⟩
  · rintro _ ⟨w, rfl⟩
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec,
      Matrix.mul_sub, Matrix.mul_one, hQ2, sub_self, zero_mulVec]
  · intro v hv
    rw [LinearMap.mem_ker, mulVecLin_apply] at hv
    refine ⟨v, ?_⟩
    rw [mulVecLin_apply, sub_mulVec, one_mulVec, hv, sub_zero]
  · rw [LinearMap.mem_ker, mulVecLin_apply] at hv
    rw [genWedderburn_eq_sub_mul_rightProj, sub_mulVec, ← mulVec_mulVec, hv, mulVec_zero, sub_zero]

/-- **Lemma 5.7, part 1 (Ameli–Shadden, sharp statement, `generalized_wedd.tex:77-83`).**
For $B = A - (AX)(Y^*AX)^+(Y^*A)$, one has $B A^+ B = B$, i.e. $B$ is a $\{2\}$-inverse (outer
inverse) of $A^+$ (correcting the misprint $B A^+ B = A^+$ in `generalized_wedd.tex:78`). -/
theorem genWedderburn_mul_pinv_mul_self (A : Matrix m n R) (X : Matrix n p R) (Y : Matrix m q R) :
    genWedderburn A X Y * A.pinv * genWedderburn A X Y = genWedderburn A X Y := by
  rw [genWedderburn_def]
  let T : Matrix m n R := (A * X) * (Yᴴ * A * X).pinv * (Yᴴ * A)
  have hTA : T * A.pinv * A = T := by
    dsimp [T]
    calc (A * X) * (Yᴴ * A * X).pinv * (Yᴴ * A) * A.pinv * A
        = (A * X) * (Yᴴ * A * X).pinv * (Yᴴ * (A * A.pinv * A)) := by
          simp only [Matrix.mul_assoc]
      _ = (A * X) * (Yᴴ * A * X).pinv * (Yᴴ * A) := by rw [mul_pinv_mul_self]
  have hAT : A * A.pinv * T = T := by
    dsimp [T]
    calc A * A.pinv * ((A * X) * (Yᴴ * A * X).pinv * (Yᴴ * A))
        = ((A * A.pinv * A) * X) * (Yᴴ * A * X).pinv * (Yᴴ * A) := by
          simp only [Matrix.mul_assoc]
      _ = (A * X) * (Yᴴ * A * X).pinv * (Yᴴ * A) := by rw [mul_pinv_mul_self]
  have hTT : T * A.pinv * T = T := by
    dsimp [T]
    calc ((A * X) * (Yᴴ * A * X).pinv * (Yᴴ * A)) * A.pinv *
          ((A * X) * (Yᴴ * A * X).pinv * (Yᴴ * A))
        = (A * X) * ((Yᴴ * A * X).pinv * (Yᴴ * (A * A.pinv * A) * X) *
          (Yᴴ * A * X).pinv) * (Yᴴ * A) := by simp only [Matrix.mul_assoc]
      _ = (A * X) * ((Yᴴ * A * X).pinv * (Yᴴ * A * X) * (Yᴴ * A * X).pinv) * (Yᴴ * A) := by
          rw [mul_pinv_mul_self]
      _ = (A * X) * (Yᴴ * A * X).pinv * (Yᴴ * A) := by rw [pinv_mul_self_mul_pinv]
  change (A - T) * A.pinv * (A - T) = A - T
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, mul_pinv_mul_self,
    hTA, hAT, hTT]
  abel

/-- **Lemma 5.7, outer-inverse phrasing (`generalized_wedd.tex:78`).**
The generalized Wedderburn reduction `genWedderburn A X Y` is an outer ($\{2\}$-)inverse of
`A.pinv`. -/
theorem isOuterInverse_pinv_genWedderburn (A : Matrix m n R) (X : Matrix n p R)
    (Y : Matrix m q R) :
    IsOuterInverse A.pinv (genWedderburn A X Y) :=
  isOuterInverse_iff.mpr (genWedderburn_mul_pinv_mul_self A X Y)

/-- **Lemma 5.7, part 2 (Ameli–Shadden, `generalized_wedd.tex:78, 84-87`).**
$A^+ B A^+$ is the generalized Wedderburn reduction of $A^+$ by $AX$ and $A^*Y$:
$$A^+ B A^+ = A^+ - (A^+ (AX))\bigl((A^*Y)^* A^+ (AX)\bigr)^+\bigl((A^*Y)^* A^+\bigr).$$ -/
theorem pinv_mul_genWedderburn_mul_pinv (A : Matrix m n R) (X : Matrix n p R) (Y : Matrix m q R) :
    A.pinv * genWedderburn A X Y * A.pinv = genWedderburn A.pinv (A * X) (Aᴴ * Y) := by
  have hM : (Aᴴ * Y)ᴴ * A.pinv * (A * X) = Yᴴ * A * X := by
    calc (Aᴴ * Y)ᴴ * A.pinv * (A * X)
        = Yᴴ * (A * A.pinv * A) * X := by
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = Yᴴ * A * X := by rw [mul_pinv_mul_self]
  rw [genWedderburn_def, genWedderburn_def, hM, Matrix.mul_sub, Matrix.sub_mul,
    pinv_mul_self_mul_pinv]
  congr 1
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- **Counterexample to the misprinted identity $B A^+ B = A^+$ in Lemma 5.7
(`generalized_wedd.tex:78`).**
For $A = X = Y = [1] \in R^{1 \times 1}$, one has $B = 0$ and $A^+ = [1]$, so
$B A^+ B = 0 = B \neq A^+$. -/
theorem counterexample_genWedderburn_mul_pinv_mul_ne_pinv :
    let A : Matrix (Fin 1) (Fin 1) R := 1
    let X : Matrix (Fin 1) (Fin 1) R := 1
    let Y : Matrix (Fin 1) (Fin 1) R := 1
    genWedderburn A X Y * A.pinv * genWedderburn A X Y = genWedderburn A X Y ∧
      genWedderburn A X Y * A.pinv * genWedderburn A X Y ≠ A.pinv := by
  intro A X Y
  have hB : genWedderburn A X Y = 0 := by
    rw [genWedderburn_def]
    simp [A, X, Y, pinv_one]
  refine ⟨genWedderburn_mul_pinv_mul_self A X Y, ?_⟩
  rw [hB, Matrix.zero_mul, Matrix.zero_mul]
  intro h
  have h1 : (0 : Matrix (Fin 1) (Fin 1) R) 0 0 = (1 : Matrix (Fin 1) (Fin 1) R) 0 0 := by
    simpa [A, pinv_one] using congrFun (congrFun h 0) 0
  exact zero_ne_one h1

/-- **Lemma 5.8 (`generalized_wedd.tex:90-103`).**
If $X - X' = (I - A^+A) W_X$ and $Y - Y' = (I - AA^+) W_Y$ for some $W_X, W_Y$, then the
generalized Wedderburn reductions of $A$ with respect to $(X, Y)$ and $(X', Y')$ coincide. -/
theorem genWedderburn_eq_of_sub_eq_proj_mul [DecidableEq m] [DecidableEq n]
    {A : Matrix m n R} {X X' : Matrix n p R} {Y Y' : Matrix m q R}
    (hX : ∃ WX : Matrix n p R, X - X' = (1 - A.pinv * A) * WX)
    (hY : ∃ WY : Matrix m q R, Y - Y' = (1 - A * A.pinv) * WY) :
    genWedderburn A X Y = genWedderburn A X' Y' := by
  rcases hX with ⟨WX, hWX⟩
  rcases hY with ⟨WY, hWY⟩
  have hAX : A * X = A * X' := by
    refine sub_eq_zero.mp ?_
    calc A * X - A * X' = A * (X - X') := (Matrix.mul_sub A X X').symm
      _ = A * ((1 - A.pinv * A) * WX) := by rw [hWX]
      _ = (A - A * A.pinv * A) * WX := by
          rw [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
      _ = 0 := by rw [mul_pinv_mul_self, sub_self, Matrix.zero_mul]
  have hYA : Yᴴ * A = Y'ᴴ * A := by
    refine sub_eq_zero.mp ?_
    calc Yᴴ * A - Y'ᴴ * A = (Y - Y')ᴴ * A := by rw [conjTranspose_sub, Matrix.sub_mul]
      _ = ((1 - A * A.pinv) * WY)ᴴ * A := by rw [hWY]
      _ = WYᴴ * ((1 - A * A.pinv)ᴴ * A) := by rw [conjTranspose_mul, Matrix.mul_assoc]
      _ = WYᴴ * ((1 - A * A.pinv) * A) := by
          rw [conjTranspose_sub, conjTranspose_one, (isHermitian_mul_pinv A).eq]
      _ = WYᴴ * (A - A * A.pinv * A) := by rw [Matrix.sub_mul, Matrix.one_mul]
      _ = 0 := by rw [mul_pinv_mul_self, sub_self, Matrix.mul_zero]
  have hYAX : Yᴴ * A * X = Y'ᴴ * A * X' := by
    rw [Matrix.mul_assoc, hAX, ← Matrix.mul_assoc, hYA]
  rw [genWedderburn_def, genWedderburn_def, hYAX, hAX, hYA]

/-- **Lemma 5.8, equivalent subspace formulation (`generalized_wedd.tex:97`).**
If $\mathcal{C}(X - X') \subseteq \mathcal{N}(A)$ and
$\mathcal{C}(Y - Y') \subseteq \mathcal{N}(A^*)$, then the generalized Wedderburn reductions of
$A$ with respect to $(X, Y)$ and $(X', Y')$ coincide. -/
theorem genWedderburn_eq_of_range_sub_le_ker
    {A : Matrix m n R} {X X' : Matrix n p R} {Y Y' : Matrix m q R}
    (hX : LinearMap.range (X - X').mulVecLin ≤ LinearMap.ker A.mulVecLin)
    (hY : LinearMap.range (Y - Y').mulVecLin ≤ LinearMap.ker Aᴴ.mulVecLin) :
    genWedderburn A X Y = genWedderburn A X' Y' := by
  classical
  have hAX : A * X = A * X' := by
    refine sub_eq_zero.mp ?_
    rw [← Matrix.mul_sub]
    refine Matrix.toLin'.injective (LinearMap.ext fun v ↦ ?_)
    rw [toLin'_apply, toLin'_apply, zero_mulVec, ← mulVec_mulVec]
    exact hX ⟨v, rfl⟩
  have hYA : Yᴴ * A = Y'ᴴ * A := by
    have hAY : Aᴴ * (Y - Y') = 0 := by
      refine Matrix.toLin'.injective (LinearMap.ext fun v ↦ ?_)
      rw [toLin'_apply, toLin'_apply, zero_mulVec, ← mulVec_mulVec]
      exact hY ⟨v, rfl⟩
    have hconj := congrArg conjTranspose hAY
    rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_sub,
      conjTranspose_zero, Matrix.sub_mul] at hconj
    exact sub_eq_zero.mp hconj
  have hYAX : Yᴴ * A * X = Y'ᴴ * A * X' := by
    rw [Matrix.mul_assoc, hAX, ← Matrix.mul_assoc, hYA]
  rw [genWedderburn_def, genWedderburn_def, hYAX, hAX, hYA]

end GeneralizedWedderburnReduction

/-! ### Section 6: Generalized Wedderburn Decomposition (`wedd_decomp.tex`) -/

section WedderburnDecomposition

variable {R m n p q : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [Fintype n] [Fintype p] [Fintype q]

/-- **Lemma 6.1, part 1 (`\label{lem:wedd_decomp}`, `wedd_decomp.tex:1-5`).**
If $\mathrm{rank}(Y^*AX) = \mathrm{rank}(A)$, then
$$A = (AX)(Y^*AX)^+(Y^*A).$$ -/
theorem eq_mul_pinv_mul_of_rank_eq {A : Matrix m n R} {X : Matrix n p R} {Y : Matrix m q R}
    (h : (Yᴴ * A * X).rank = A.rank) :
    A = (A * X) * (Yᴴ * A * X).pinv * (Yᴴ * A) := by
  have hrank : (genWedderburn A X Y).rank = 0 := by
    rw [(rank_genWedderburn A X Y).2, h, Nat.sub_self]
  have h0 : genWedderburn A X Y = 0 := eq_zero_of_rank_eq_zero hrank
  rw [genWedderburn_def] at h0
  exact sub_eq_zero.mp h0

private lemma pinv_mul_eq_of_ker_eq {k : Type*} [Fintype k]
    {B : Matrix m n R} {C : Matrix k n R}
    (hker : LinearMap.ker B.mulVecLin = LinearMap.ker C.mulVecLin) :
    B.pinv * B = C.pinv * C := by
  refine (range_conjTranspose_eq_iff_pinv_mul_eq B C).mp ?_
  rw [range_mulVecLin_eq_iff_ker_conjTranspose_eq, conjTranspose_conjTranspose,
    conjTranspose_conjTranspose]
  exact hker

/-- **Lemma 6.1, part 2 (`\label{lem:wedd_decomp}`, `wedd_decomp.tex:7-8`).**
If $\mathrm{rank}(Y^*AX) = \mathrm{rank}(A)$, then
$$A^+ = (Y^*A)^+ (Y^*AX) (AX)^+.$$ -/
theorem pinv_eq_pinv_mul_mul_pinv_of_rank_eq {A : Matrix m n R} {X : Matrix n p R}
    {Y : Matrix m q R} (h : (Yᴴ * A * X).rank = A.rank) :
    A.pinv = (Yᴴ * A).pinv * (Yᴴ * A * X) * (A * X).pinv := by
  let M : Matrix q p R := Yᴴ * A * X
  let G : Matrix n m R := (Yᴴ * A).pinv * M * (A * X).pinv
  have hA : A = (A * X) * M.pinv * (Yᴴ * A) := eq_mul_pinv_mul_of_rank_eq h
  have hAX_rank : (A * X).rank = A.rank := by
    refine le_antisymm (rank_mul_le_left A X) ?_
    calc A.rank = (Yᴴ * (A * X)).rank := by rw [← Matrix.mul_assoc, h]
      _ ≤ (A * X).rank := rank_mul_le_right Yᴴ (A * X)
  have hYA_rank : (Yᴴ * A).rank = A.rank := by
    refine le_antisymm (rank_mul_le_right Yᴴ A) ?_
    calc A.rank = ((Yᴴ * A) * X).rank := h.symm
      _ ≤ (Yᴴ * A).rank := rank_mul_le_left (Yᴴ * A) X
  have hProjAX : (A * X) * (A * X).pinv = A * A.pinv :=
    (range_mulVecLin_eq_iff_mul_pinv_eq (A * X) A).mp
      (range_mulVecLin_mul_eq_of_rank_eq hAX_rank)
  have hProjYA : (Yᴴ * A).pinv * (Yᴴ * A) = A.pinv * A :=
    pinv_mul_eq_of_ker_eq (ker_mulVecLin_mul_eq_of_rank_eq hYA_rank)
  have hProjM_right : M.pinv * M = (A * X).pinv * (A * X) := by
    have hMker : LinearMap.ker M.mulVecLin = LinearMap.ker (A * X).mulVecLin := by
      have hMeq : M = Yᴴ * (A * X) := by dsimp [M]; rw [Matrix.mul_assoc]
      rw [hMeq]
      refine ker_mulVecLin_mul_eq_of_rank_eq ?_
      rw [← hMeq, h, hAX_rank]
    exact pinv_mul_eq_of_ker_eq hMker
  have hProjM_left : M * M.pinv = (Yᴴ * A) * (Yᴴ * A).pinv := by
    have hMrange : LinearMap.range M.mulVecLin = LinearMap.range (Yᴴ * A).mulVecLin := by
      dsimp [M]
      exact range_mulVecLin_mul_eq_of_rank_eq (h.trans hYA_rank.symm)
    exact (range_mulVecLin_eq_iff_mul_pinv_eq M (Yᴴ * A)).mp hMrange
  have hGA_YA : G * A = (Yᴴ * A).pinv * (Yᴴ * A) := by
    calc G * A
        = ((Yᴴ * A).pinv * M * (A * X).pinv) * ((A * X) * M.pinv * (Yᴴ * A)) := by
          dsimp [G]; rw [← hA]
      _ = (Yᴴ * A).pinv * M * ((A * X).pinv * (A * X)) * M.pinv * (Yᴴ * A) := by
          simp only [Matrix.mul_assoc]
      _ = (Yᴴ * A).pinv * (M * M.pinv * M) * M.pinv * (Yᴴ * A) := by
          rw [← hProjM_right]; simp only [Matrix.mul_assoc]
      _ = (Yᴴ * A).pinv * (M * M.pinv) * (Yᴴ * A) := by
          rw [mul_pinv_mul_self]; simp only [Matrix.mul_assoc]
      _ = ((Yᴴ * A).pinv * (Yᴴ * A) * (Yᴴ * A).pinv) * (Yᴴ * A) := by
          rw [hProjM_left]; simp only [Matrix.mul_assoc]
      _ = (Yᴴ * A).pinv * (Yᴴ * A) := by rw [pinv_mul_self_mul_pinv]
  have hGA : G * A = A.pinv * A := hGA_YA.trans hProjYA
  have hAG : A * G = A * A.pinv := by
    calc A * G
        = ((A * X) * M.pinv * (Yᴴ * A)) * ((Yᴴ * A).pinv * M * (A * X).pinv) := by
          dsimp [G]; rw [← hA]
      _ = (A * X) * M.pinv * ((Yᴴ * A) * (Yᴴ * A).pinv) * M * (A * X).pinv := by
          simp only [Matrix.mul_assoc]
      _ = (A * X) * (M.pinv * M * M.pinv) * M * (A * X).pinv := by
          rw [← hProjM_left]; simp only [Matrix.mul_assoc]
      _ = (A * X) * (M.pinv * M) * (A * X).pinv := by
          rw [pinv_mul_self_mul_pinv]; simp only [Matrix.mul_assoc]
      _ = ((A * X) * (A * X).pinv * (A * X)) * (A * X).pinv := by
          rw [hProjM_right]; simp only [Matrix.mul_assoc]
      _ = (A * X) * (A * X).pinv := by rw [mul_pinv_mul_self]
      _ = A * A.pinv := hProjAX
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [hAG, mul_pinv_mul_self]
  · calc G * A * G = ((Yᴴ * A).pinv * (Yᴴ * A)) * ((Yᴴ * A).pinv * M * (A * X).pinv) := by
          rw [hGA_YA]
      _ = ((Yᴴ * A).pinv * (Yᴴ * A) * (Yᴴ * A).pinv) * M * (A * X).pinv := by
          simp only [Matrix.mul_assoc]
      _ = G := by rw [pinv_mul_self_mul_pinv]
  · rw [hAG]; exact isHermitian_mul_pinv A
  · rw [hGA]; exact isHermitian_pinv_mul A

/-- **Corollary 6.2 (`wedd_decomp.tex:33-42`).**
When $\mathrm{rank}(Y^*AX) = \mathrm{rank}(A)$, the projections $P = (AX)(Y^*AX)^+Y^*$ and
$Q = X(Y^*AX)^+(Y^*A)$ satisfy $PAQ = PA = AQ = A$, $P^2 = P$, $Q^2 = Q$,
$\mathcal{C}(P) = \mathcal{C}(A)$, and $\mathcal{N}(Q) = \mathcal{N}(A)$. -/
theorem wedd_decomp_projs {A : Matrix m n R} {X : Matrix n p R} {Y : Matrix m q R}
    (h : (Yᴴ * A * X).rank = A.rank) :
    let P := wedderburnLeftProj A X Y
    let Q := wedderburnRightProj A X Y
    P * A * Q = A ∧ P * A = A ∧ A * Q = A ∧
      IsIdempotentElem P ∧ IsIdempotentElem Q ∧
      LinearMap.range P.mulVecLin = LinearMap.range A.mulVecLin ∧
      LinearMap.ker Q.mulVecLin = LinearMap.ker A.mulVecLin := by
  intro P Q
  have hPA : P * A = A := by
    dsimp [P]
    rw [wedderburnLeftProj_def]
    calc (A * X) * (Yᴴ * A * X).pinv * Yᴴ * A
        = (A * X) * (Yᴴ * A * X).pinv * (Yᴴ * A) := by simp only [Matrix.mul_assoc]
      _ = A := (eq_mul_pinv_mul_of_rank_eq h).symm
  have hAQ : A * Q = A := by
    dsimp [Q]
    rw [wedderburnRightProj_def]
    calc A * (X * (Yᴴ * A * X).pinv * (Yᴴ * A))
        = (A * X) * (Yᴴ * A * X).pinv * (Yᴴ * A) := by simp only [Matrix.mul_assoc]
      _ = A := (eq_mul_pinv_mul_of_rank_eq h).symm
  have hPAQ : P * A * Q = A := by rw [hPA, hAQ]
  have hRangeP : LinearMap.range P.mulVecLin = LinearMap.range A.mulVecLin := by
    have hPeq : P = A * (X * (Yᴴ * A * X).pinv * Yᴴ) := by
      dsimp [P]; rw [wedderburnLeftProj_def]; simp only [Matrix.mul_assoc]
    rw [hPeq]
    refine range_mulVecLin_mul_eq_of_rank_eq ?_
    rw [← hPeq]
    exact (rank_wedderburnLeftProj A X Y).trans h
  have hKerQ : LinearMap.ker Q.mulVecLin = LinearMap.ker A.mulVecLin := by
    have hQeq : Q = (X * (Yᴴ * A * X).pinv * Yᴴ) * A := by
      dsimp [Q]; rw [wedderburnRightProj_def]; simp only [Matrix.mul_assoc]
    rw [hQeq]
    refine ker_mulVecLin_mul_eq_of_rank_eq ?_
    rw [← hQeq]
    exact (rank_wedderburnRightProj A X Y).trans h
  exact ⟨hPAQ, hPA, hAQ, isIdempotentElem_wedderburnLeftProj A X Y,
    isIdempotentElem_wedderburnRightProj A X Y, hRangeP, hKerQ⟩

/-- **Corollary 6.3 (`wedd_decomp.tex:44-50`, meta-factorization).**
If $\mathrm{rank}(Y^*AX) = \mathrm{rank}(A)$, then $A = P A Q$ with $P = (AX)(Y^*AX)^+Y^*$ and
$Q = X(Y^*AX)^+(Y^*A)$. -/
theorem metaFactorization_of_rank_eq {A : Matrix m n R} {X : Matrix n p R} {Y : Matrix m q R}
    (h : (Yᴴ * A * X).rank = A.rank) :
    A = wedderburnLeftProj A X Y * A * wedderburnRightProj A X Y :=
  (wedd_decomp_projs h).1.symm

/-- **Corollary 6.2, sharp repair for $\mathcal{N}(P)$ (`wedd_decomp.tex:35`).**
If $\mathrm{rank}(Y^*AX) = \mathrm{rank}(A)$ and $\mathrm{rank}(Y) = \mathrm{rank}(A)$, then
$\mathcal{N}(P) = \mathcal{N}(Y^*)$. -/
theorem ker_wedderburnLeftProj_eq_ker_conjTranspose_of_rank_eq
    {A : Matrix m n R} {X : Matrix n p R} {Y : Matrix m q R}
    (h : (Yᴴ * A * X).rank = A.rank) (hY : Y.rank = A.rank) :
    LinearMap.ker (wedderburnLeftProj A X Y).mulVecLin = LinearMap.ker Yᴴ.mulVecLin := by
  rw [wedderburnLeftProj_def]
  refine ker_mulVecLin_mul_eq_of_rank_eq ?_
  rw [← wedderburnLeftProj_def, rank_wedderburnLeftProj, rank_conjTranspose_of_field, h, hY]

/-- **Corollary 6.2, sharp repair for $\mathcal{C}(Q)$ (`wedd_decomp.tex:36`).**
If $\mathrm{rank}(Y^*AX) = \mathrm{rank}(A)$ and $\mathrm{rank}(X) = \mathrm{rank}(A)$, then
$\mathcal{C}(Q) = \mathcal{C}(X)$. -/
theorem range_wedderburnRightProj_eq_range_of_rank_eq
    {A : Matrix m n R} {X : Matrix n p R} {Y : Matrix m q R}
    (h : (Yᴴ * A * X).rank = A.rank) (hX : X.rank = A.rank) :
    LinearMap.range (wedderburnRightProj A X Y).mulVecLin = LinearMap.range X.mulVecLin := by
  have hQeq : wedderburnRightProj A X Y = X * ((Yᴴ * A * X).pinv * (Yᴴ * A)) := by
    rw [wedderburnRightProj_def, Matrix.mul_assoc]
  rw [hQeq]
  refine range_mulVecLin_mul_eq_of_rank_eq ?_
  rw [← hQeq, rank_wedderburnRightProj, h, hX]

/-- **Counterexample to the unguarded subspace equalities in Corollary 6.2
(`wedd_decomp.tex:35-36`).**
For $A = \mathrm{diag}(1, 0)$ and $X = Y = I_2$, one has $\mathrm{rank}(Y^*AX) = \mathrm{rank}(A)$,
yet $\mathcal{N}(P) \neq \mathcal{N}(Y^*)$, $\mathcal{N}(Y^*) \neq \mathcal{C}(Y)$, and
$\mathcal{C}(Q) \neq \mathcal{C}(X)$. -/
theorem counterexample_wedd_decomp_cor_ker_and_range :
    let A : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![1, 0], ![0, 0]]
    let X : Matrix (Fin 2) (Fin 2) R := 1
    let Y : Matrix (Fin 2) (Fin 2) R := 1
    (Yᴴ * A * X).rank = A.rank ∧
      LinearMap.ker (wedderburnLeftProj A X Y).mulVecLin ≠ LinearMap.ker Yᴴ.mulVecLin ∧
      LinearMap.ker Yᴴ.mulVecLin ≠ LinearMap.range Y.mulVecLin ∧
      LinearMap.range (wedderburnRightProj A X Y).mulVecLin ≠ LinearMap.range X.mulVecLin := by
  intro A X Y
  have hYAX : Yᴴ * A * X = A := by simp [X, Y]
  have hAA : A * A = A := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
  have hP : wedderburnLeftProj A X Y = A := by
    rw [wedderburnLeftProj_def, hYAX]
    simp only [X, Y, Matrix.mul_one, conjTranspose_one]
    rw [pinv_fin_two_proj, hAA]
  have hQ : wedderburnRightProj A X Y = A := by
    rw [wedderburnRightProj_def, hYAX]
    simp only [X, Y, Matrix.one_mul, conjTranspose_one]
    rw [pinv_fin_two_proj, hAA]
  have hKerNe :
      LinearMap.ker (wedderburnLeftProj A X Y).mulVecLin ≠ LinearMap.ker Yᴴ.mulVecLin := by
    rw [hP]
    intro heq
    have hmem : ![0, (1 : R)] ∈ LinearMap.ker A.mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply]
      ext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [heq, LinearMap.mem_ker, mulVecLin_apply] at hmem
    have h1 := congrFun hmem 1
    simp [Y] at h1
  have hKerRangeNe : LinearMap.ker Yᴴ.mulVecLin ≠ LinearMap.range Y.mulVecLin := by
    intro heq
    have hmem : ![(1 : R), 0] ∈ LinearMap.range Y.mulVecLin :=
      ⟨![1, 0], by simp [Y]⟩
    rw [← heq, LinearMap.mem_ker, mulVecLin_apply] at hmem
    have h0 := congrFun hmem 0
    simp [Y] at h0
  have hRangeNe :
      LinearMap.range (wedderburnRightProj A X Y).mulVecLin ≠ LinearMap.range X.mulVecLin := by
    rw [hQ]
    intro heq
    have hmem : ![0, (1 : R)] ∈ LinearMap.range X.mulVecLin :=
      ⟨![0, 1], by simp [X]⟩
    rw [← heq] at hmem
    rcases hmem with ⟨v, hv⟩
    have h1 := congrFun hv 1
    simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1
  exact ⟨by rw [hYAX], hKerNe, hKerRangeNe, hRangeNe⟩

/-- **Lemma 6.4 (sharp repaired converse meta-factorization, `wedd_decomp.tex:53-73`).**
If $A = PAQ$ where $P \in R^{m \times m}$ and $Q \in R^{n \times n}$ are idempotent projections
with $\mathrm{rank}(P) = \mathrm{rank}(A)$ and $\mathrm{rank}(Q) = \mathrm{rank}(A)$, then
there exist $X \in R^{n \times n}$ and $Y \in R^{m \times m}$ (explicitly $X = Q$ and $Y = P^*$)
such that $P = (AX)(Y^*AX)^+Y^*$, $Q = X(Y^*AX)^+(Y^*A)$, and
$\mathrm{rank}(Y^*AX) = \mathrm{rank}(A)$. -/
theorem exists_wedderburn_of_metaFactorization {A : Matrix m n R} {P : Matrix m m R}
    {Q : Matrix n n R} (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hPAQ : P * A * Q = A)
    (hPrank : P.rank = A.rank) (hQrank : Q.rank = A.rank) :
    ∃ (X : Matrix n n R) (Y : Matrix m m R),
      P = wedderburnLeftProj A X Y ∧ Q = wedderburnRightProj A X Y ∧
        (Yᴴ * A * X).rank = A.rank := by
  have hPA : P * A = A := by
    calc P * A = P * (P * A * Q) := by rw [hPAQ]
      _ = (P * P) * A * Q := by simp only [Matrix.mul_assoc]
      _ = P * A * Q := by rw [hP.eq]
      _ = A := hPAQ
  have hAQ : A * Q = A := by
    calc A * Q = (P * A * Q) * Q := by rw [hPAQ]
      _ = P * A * (Q * Q) := by simp only [Matrix.mul_assoc]
      _ = P * A * Q := by rw [hQ.eq]
      _ = A := hPAQ
  have hRangePA : LinearMap.range P.mulVecLin = LinearMap.range A.mulVecLin := by
    refine (Submodule.eq_of_le_of_finrank_eq ?_ hPrank.symm).symm
    rw [← hPA, mulVecLin_mul]
    exact LinearMap.range_comp_le_range A.mulVecLin P.mulVecLin
  have hAApinvP : (A * A.pinv) * P = P :=
    (range_mulVecLin_le_iff_mul_pinv_mul_eq A P).mp hRangePA.le
  have hRangeQA : LinearMap.range Qᴴ.mulVecLin = LinearMap.range Aᴴ.mulVecLin := by
    have hQA_conj : Qᴴ * Aᴴ = Aᴴ := by
      rw [← conjTranspose_mul, hAQ]
    have hrankConj : Aᴴ.rank = Qᴴ.rank := by
      rw [rank_conjTranspose_of_field, rank_conjTranspose_of_field, hQrank]
    refine (Submodule.eq_of_le_of_finrank_eq ?_ hrankConj).symm
    rw [← hQA_conj, mulVecLin_mul]
    exact LinearMap.range_comp_le_range Aᴴ.mulVecLin Qᴴ.mulVecLin
  have hQApinvA : Q * (A.pinv * A) = Q := by
    have h1 : (A.pinv * A) * Qᴴ = Qᴴ :=
      (range_mulVecLin_le_conjTranspose_iff_pinv_mul_mul_eq A Qᴴ).mp hRangeQA.le
    have h2 := congrArg conjTranspose h1
    rw [conjTranspose_mul, conjTranspose_conjTranspose, (isHermitian_pinv_mul A).eq] at h2
    exact h2
  refine ⟨Q, Pᴴ, ?_, ?_, ?_⟩
  · rw [wedderburnLeftProj_def, conjTranspose_conjTranspose, hPAQ, hAQ, hAApinvP]
  · rw [wedderburnRightProj_def, conjTranspose_conjTranspose, hPAQ, hPA, Matrix.mul_assoc,
      hQApinvA]
  · rw [conjTranspose_conjTranspose, hPAQ]

end WedderburnDecomposition

/-- **Counterexample to Lemma 6.4 without the rank hypotheses
$\mathrm{rank}(P) = \mathrm{rank}(Q) = \mathrm{rank}(A)$ (`wedd_decomp.tex:53-57`).**
For $A = \mathrm{diag}(1, 0)$ and $P = Q = I_2$, both $P$ and $Q$ are idempotent with $PAQ = A$,
yet for *every* choice of finite index types `p, q` and matrices $X \in R^{2 \times p}$,
$Y \in R^{2 \times q}$, neither $P$ nor $Q$ can equal the corresponding generalized Wedderburn
projection because those projections have rank at most $\mathrm{rank}(A) \le 1 < 2$. -/
theorem counterexample_metaFactorization_converse_without_rank.{u, v, w}
    {R : Type u} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R] :
    let A : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![1, 0], ![0, 0]]
    let P : Matrix (Fin 2) (Fin 2) R := 1
    let Q : Matrix (Fin 2) (Fin 2) R := 1
    IsIdempotentElem P ∧ IsIdempotentElem Q ∧ P * A * Q = A ∧
      ∀ {p : Type v} {q : Type w} [Fintype p] [Fintype q]
        (X : Matrix (Fin 2) p R) (Y : Matrix (Fin 2) q R),
        P ≠ wedderburnLeftProj A X Y ∧ Q ≠ wedderburnRightProj A X Y := by
  intro A P Q
  have hArank : A.rank ≤ 1 := by
    let u : Matrix (Fin 2) (Fin 1) R := Matrix.of ![![1], ![0]]
    let v : Matrix (Fin 1) (Fin 2) R := Matrix.of ![![1, 0]]
    have hAuv : A = u * v := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A, u, v, Matrix.mul_apply]
    calc A.rank = (u * v).rank := by rw [hAuv]
      _ ≤ u.rank := rank_mul_le_left u v
      _ ≤ Fintype.card (Fin 1) := rank_le_card_width u
      _ = 1 := Fintype.card_fin 1
  have h1rank : (1 : Matrix (Fin 2) (Fin 2) R).rank = 2 := by
    rw [rank_one, Fintype.card_fin]
  refine ⟨Matrix.mul_one 1, Matrix.mul_one 1, by simp [P, Q], fun X Y ↦ ⟨?_, ?_⟩⟩
  · intro hEq
    have hr1 : P.rank = (wedderburnLeftProj A X Y).rank := congrArg Matrix.rank hEq
    rw [rank_wedderburnLeftProj] at hr1
    have hr2 : (Yᴴ * A * X).rank ≤ A.rank := (rank_genWedderburn A X Y).1
    dsimp [P] at hr1
    omega
  · intro hEq
    have hr1 : Q.rank = (wedderburnRightProj A X Y).rank := congrArg Matrix.rank hEq
    rw [rank_wedderburnRightProj] at hr1
    have hr2 : (Yᴴ * A * X).rank ≤ A.rank := (rank_genWedderburn A X Y).1
    dsimp [Q] at hr1
    omega

end Papers.arxiv_2406_03992
