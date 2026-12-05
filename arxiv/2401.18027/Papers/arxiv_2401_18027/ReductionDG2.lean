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

public import Papers.arxiv_2401_18027.ReductionDB
public import TauCeti.LinearAlgebra.RootSystem.DiagramPermutations.Basic

/-!
# $\mathbb{Z}_3$ Triality Reduction: $\mathbf{D}_4^{(1)} \to \mathbf{G}_2^{(1)}$ and Proposition 1

Formalizes Section 4.3 (lines 676–716 of `main.tex`): the
$\mathbb{Z}_3$ outer automorphism $\mathcal{W}^\#$ of $\mathbf{D}_4^{(1)}$ (`\eqref{eq:a}`), its
order-$3$ action cycling $\alpha_1 \mapsto \alpha_3 \mapsto \alpha_4 \mapsto \alpha_1$ and fixing
$\alpha_0, \alpha_2$ (`\eqref{eq:b}`, linked to `TauCeti.trialityPermD4`), the $\mathbb{Z}_3$-
averaged roots $\{\beta_0, \beta_2, \beta_1\}$ of $\mathbf{G}_2^{(1)}$ (`main.tex:689-692`),
their Kac marks $(n_0, n_1, n_2) = (1, 3, 2)$, null-root relation
$\beta_0 + 3\beta_1 + 2\beta_2 = 0$, and Cartan matrix,
the fixed-point subspace $\ker(\mathcal{W}^\# - \mathrm{id})$, the reduction of
$\mathcal{H}_{\mathbf{D}_4^{(1)}}$ to $\mathcal{H}_{\mathbf{G}_2^{(1)}}$ (`\eqref{eq:Ham-G2}`),
Proposition 1 (`\eqref{eq:rhf}`, `\eqref{eq:c}`), and non-vacuity checks.

## Main declarations

- `Papers.arxiv_2401_18027.d4TrialityOperator`: $\mathbb{Z}_3$ outer automorphism
  $\mathcal{W}^\#$ on $\mathbb{E}^4$ (`\eqref{eq:a}`).
- `Papers.arxiv_2401_18027.d4TrialityOperator_pow_three`: $(\mathcal{W}^\#)^3 = \mathrm{id}$.
- `Papers.arxiv_2401_18027.d4TrialityOperator_dAffineRoot`: $\mathcal{W}^\#$ fixes $\alpha_0,
  \alpha_2$ and cycles $\alpha_1 \mapsto \alpha_3 \mapsto \alpha_4 \mapsto \alpha_1$
  (`\eqref{eq:b}`).
- `Papers.arxiv_2401_18027.g2AffineRoot`, `Papers.arxiv_2401_18027.g2AffineMark`: admissible
  roots $\{\beta_0, \beta_2, \beta_1\}$ and Kac marks $(1, 2, 3)$ of $\mathbf{G}_2^{(1)}$.
- `Papers.arxiv_2401_18027.d4TrialityHamiltonianDensity_eq_g2Affine`: restriction of
  $\mathcal{H}_{\mathbf{D}_4^{(1)}}$ onto $\ker(\mathcal{W}^\# - \mathrm{id})$ yields
  $\mathcal{H}_{\mathbf{G}_2^{(1)}}$ (`\eqref{eq:Ham-G2}`, Proposition 1 `\eqref{eq:c}`).
- `Papers.arxiv_2401_18027.proposition_1_rhf_reductions`: unified formalization of
  Proposition 1 (`\eqref{eq:rhf}`, `\eqref{eq:c}`).

## Source correspondence

- `main.tex` lines 676–716 (`\label{eq:a}`, Proposition 1 `\label{eq:rhf}`).
-/

public section

namespace Papers.arxiv_2401_18027

open scoped RealInnerProductSpace

/-! ### $\mathbb{Z}_3$ Triality Outer Automorphism $\mathcal{W}^\#$ of $\mathbf{D}_4^{(1)}$ -/

/-- The $\mathbb{Z}_3$ outer automorphism $\mathcal{W}^\#$ of $\mathbf{D}_4^{(1)}$ acting on
$\mathbb{E}^4$ (`\eqref{eq:a}`, `main.tex:679-682`):
$$\mathcal{W}^\#(e_1) = \tfrac{1}{2}(e_1 + e_2 + e_3 - e_4), \quad
\mathcal{W}^\#(e_2) = \tfrac{1}{2}(e_1 + e_2 - e_3 + e_4),$$
$$\mathcal{W}^\#(e_3) = \tfrac{1}{2}(e_1 - e_2 + e_3 + e_4), \quad
\mathcal{W}^\#(e_4) = \tfrac{1}{2}(e_1 - e_2 - e_3 - e_4).$$ -/
noncomputable def d4TrialityOperator :
    EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun x := WithLp.toLp 2 fun i : Fin 4 ↦ match i with
    | 0 => (1 / 2 : ℝ) * (x 0 + x 1 + x 2 + x 3)
    | 1 => (1 / 2 : ℝ) * (x 0 + x 1 - x 2 - x 3)
    | 2 => (1 / 2 : ℝ) * (x 0 - x 1 + x 2 - x 3)
    | 3 => (1 / 2 : ℝ) * (-x 0 + x 1 + x 2 - x 3)
  map_add' x y := by
    ext i
    rcases i with ⟨_ | _ | _ | _ | k, hk⟩
    · change (1 / 2 : ℝ) * ((x 0 + y 0) + (x 1 + y 1) + (x 2 + y 2) + (x 3 + y 3)) =
        (1 / 2 : ℝ) * (x 0 + x 1 + x 2 + x 3) + (1 / 2 : ℝ) * (y 0 + y 1 + y 2 + y 3); ring
    · change (1 / 2 : ℝ) * ((x 0 + y 0) + (x 1 + y 1) - (x 2 + y 2) - (x 3 + y 3)) =
        (1 / 2 : ℝ) * (x 0 + x 1 - x 2 - x 3) + (1 / 2 : ℝ) * (y 0 + y 1 - y 2 - y 3); ring
    · change (1 / 2 : ℝ) * ((x 0 + y 0) - (x 1 + y 1) + (x 2 + y 2) - (x 3 + y 3)) =
        (1 / 2 : ℝ) * (x 0 - x 1 + x 2 - x 3) + (1 / 2 : ℝ) * (y 0 - y 1 + y 2 - y 3); ring
    · change (1 / 2 : ℝ) * (-(x 0 + y 0) + (x 1 + y 1) + (x 2 + y 2) - (x 3 + y 3)) =
        (1 / 2 : ℝ) * (-x 0 + x 1 + x 2 - x 3) + (1 / 2 : ℝ) * (-y 0 + y 1 + y 2 - y 3); ring
    · omega
  map_smul' c x := by
    ext i
    rcases i with ⟨_ | _ | _ | _ | k, hk⟩
    · change (1 / 2 : ℝ) * (c * x 0 + c * x 1 + c * x 2 + c * x 3) =
        c * ((1 / 2 : ℝ) * (x 0 + x 1 + x 2 + x 3)); ring
    · change (1 / 2 : ℝ) * (c * x 0 + c * x 1 - c * x 2 - c * x 3) =
        c * ((1 / 2 : ℝ) * (x 0 + x 1 - x 2 - x 3)); ring
    · change (1 / 2 : ℝ) * (c * x 0 - c * x 1 + c * x 2 - c * x 3) =
        c * ((1 / 2 : ℝ) * (x 0 - x 1 + x 2 - x 3)); ring
    · change (1 / 2 : ℝ) * (-(c * x 0) + c * x 1 + c * x 2 - c * x 3) =
        c * ((1 / 2 : ℝ) * (-x 0 + x 1 + x 2 - x 3)); ring
    · omega

/-- Coordinate evaluation of `d4TrialityOperator` on `Fin 4`. -/
theorem d4TrialityOperator_apply_coords (x : EuclideanSpace ℝ (Fin 4)) :
    d4TrialityOperator x 0 = (1 / 2 : ℝ) * (x 0 + x 1 + x 2 + x 3) ∧
    d4TrialityOperator x 1 = (1 / 2 : ℝ) * (x 0 + x 1 - x 2 - x 3) ∧
    d4TrialityOperator x 2 = (1 / 2 : ℝ) * (x 0 - x 1 + x 2 - x 3) ∧
    d4TrialityOperator x 3 = (1 / 2 : ℝ) * (-x 0 + x 1 + x 2 - x 3) := by
  unfold d4TrialityOperator
  exact ⟨rfl, rfl, rfl, rfl⟩

@[simp]
theorem d4TrialityOperator_apply_zero (x : EuclideanSpace ℝ (Fin 4)) :
    d4TrialityOperator x 0 = (1 / 2 : ℝ) * (x 0 + x 1 + x 2 + x 3) := by
  unfold d4TrialityOperator; rfl

@[simp]
theorem d4TrialityOperator_apply_one (x : EuclideanSpace ℝ (Fin 4)) :
    d4TrialityOperator x 1 = (1 / 2 : ℝ) * (x 0 + x 1 - x 2 - x 3) := by
  unfold d4TrialityOperator; rfl

@[simp]
theorem d4TrialityOperator_apply_two (x : EuclideanSpace ℝ (Fin 4)) :
    d4TrialityOperator x 2 = (1 / 2 : ℝ) * (x 0 - x 1 + x 2 - x 3) := by
  unfold d4TrialityOperator; rfl

@[simp]
theorem d4TrialityOperator_apply_three (x : EuclideanSpace ℝ (Fin 4)) :
    d4TrialityOperator x 3 = (1 / 2 : ℝ) * (-x 0 + x 1 + x 2 - x 3) := by
  unfold d4TrialityOperator; rfl

/-- Order-$3$ property $(\mathcal{W}^\#)^3 = \mathrm{id}$ of the triality operator. -/
theorem d4TrialityOperator_pow_three (x : EuclideanSpace ℝ (Fin 4)) :
    d4TrialityOperator (d4TrialityOperator (d4TrialityOperator x)) = x := by
  ext i
  rcases i with ⟨_ | _ | _ | _ | k, hk⟩
  · simp; ring
  · simp; ring
  · simp; ring
  · simp; ring
  · omega

/-- `d4TrialityOperator` is orthogonal on $\mathbb{E}^4$. -/
theorem inner_d4TrialityOperator (x y : EuclideanSpace ℝ (Fin 4)) :
    ⟪d4TrialityOperator x, d4TrialityOperator y⟫ = ⟪x, y⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_four,
    d4TrialityOperator_apply_zero, d4TrialityOperator_apply_one,
    d4TrialityOperator_apply_two, d4TrialityOperator_apply_three]
  ring

/-- Action of $\mathcal{W}^\#$ on the orthonormal basis $e_1, e_2, e_3, e_4$ (`\eqref{eq:a}`). -/
theorem d4TrialityOperator_stdBasisVec :
    d4TrialityOperator (stdBasisVec 4 0) =
      (1 / 2 : ℝ) • (stdBasisVec 4 0 + stdBasisVec 4 1 + stdBasisVec 4 2 - stdBasisVec 4 3) ∧
    d4TrialityOperator (stdBasisVec 4 1) =
      (1 / 2 : ℝ) • (stdBasisVec 4 0 + stdBasisVec 4 1 - stdBasisVec 4 2 + stdBasisVec 4 3) ∧
    d4TrialityOperator (stdBasisVec 4 2) =
      (1 / 2 : ℝ) • (stdBasisVec 4 0 - stdBasisVec 4 1 + stdBasisVec 4 2 + stdBasisVec 4 3) ∧
    d4TrialityOperator (stdBasisVec 4 3) =
      (1 / 2 : ℝ) • (stdBasisVec 4 0 - stdBasisVec 4 1 - stdBasisVec 4 2 - stdBasisVec 4 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (ext i; rcases i with ⟨_ | _ | _ | _ | k, hk⟩
     · simp [stdBasisVec_apply]
     · simp [stdBasisVec_apply]
     · simp [stdBasisVec_apply]
     · simp [stdBasisVec_apply]
     · omega)

/-- Action of $\mathcal{W}^\#$ on the five admissible roots of $\mathbf{D}_4^{(1)}$
(`\eqref{eq:b}`, `main.tex:684-687`):
$\mathcal{W}^\#(\alpha_0) = \alpha_0$, $\mathcal{W}^\#(\alpha_2) = \alpha_2$,
$\mathcal{W}^\#(\alpha_1) = \alpha_3$, $\mathcal{W}^\#(\alpha_3) = \alpha_4$, and
$\mathcal{W}^\#(\alpha_4) = \alpha_1$. -/
theorem d4TrialityOperator_dAffineRoot :
    d4TrialityOperator (dAffineRoot 3 (by omega) ⟨0, by omega⟩) =
      dAffineRoot 3 (by omega) ⟨0, by omega⟩ ∧
    d4TrialityOperator (dAffineRoot 3 (by omega) ⟨2, by omega⟩) =
      dAffineRoot 3 (by omega) ⟨2, by omega⟩ ∧
    d4TrialityOperator (dAffineRoot 3 (by omega) ⟨1, by omega⟩) =
      dAffineRoot 3 (by omega) ⟨3, by omega⟩ ∧
    d4TrialityOperator (dAffineRoot 3 (by omega) ⟨3, by omega⟩) =
      dAffineRoot 3 (by omega) ⟨4, by omega⟩ ∧
    d4TrialityOperator (dAffineRoot 3 (by omega) ⟨4, by omega⟩) =
      dAffineRoot 3 (by omega) ⟨1, by omega⟩ := by
  have ha1 : dAffineRoot 3 (by omega) ⟨1, by omega⟩ = stdBasisVec 4 0 - stdBasisVec 4 1 :=
    dAffineRoot_of_pos_le 3 (by omega) ⟨1, by omega⟩ (by simp) (by simp)
  have ha2 : dAffineRoot 3 (by omega) ⟨2, by omega⟩ = stdBasisVec 4 1 - stdBasisVec 4 2 :=
    dAffineRoot_of_pos_le 3 (by omega) ⟨2, by omega⟩ (by simp) (by simp)
  have ha3 : dAffineRoot 3 (by omega) ⟨3, by omega⟩ = stdBasisVec 4 2 - stdBasisVec 4 3 :=
    dAffineRoot_of_pos_le 3 (by omega) ⟨3, by omega⟩ (by simp) (by simp)
  rw [ha1, ha2, ha3, dAffineRoot_zero, dAffineRoot_last]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext i; rcases i with ⟨_ | _ | _ | _ | k, hk⟩
     · simp only [stdBasisVec_apply, PiLp.neg_apply, PiLp.add_apply, PiLp.sub_apply,
         d4TrialityOperator_apply_zero, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
         Nat.reduceAdd, Nat.add_one_sub_one, ↓reduceIte, Fin.reduceEq, one_ne_zero, zero_ne_one]
       ring
     · simp only [stdBasisVec_apply, PiLp.neg_apply, PiLp.add_apply, PiLp.sub_apply,
         d4TrialityOperator_apply_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
         Nat.reduceAdd, Nat.add_one_sub_one, ↓reduceIte, Fin.reduceEq, one_ne_zero, zero_ne_one]
       ring
     · simp only [stdBasisVec_apply, PiLp.neg_apply, PiLp.add_apply, PiLp.sub_apply,
         d4TrialityOperator_apply_two, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
         Nat.reduceAdd, Nat.add_one_sub_one, ↓reduceIte, Fin.reduceEq, one_ne_zero, zero_ne_one]
       ring
     · simp only [stdBasisVec_apply, PiLp.neg_apply, PiLp.add_apply, PiLp.sub_apply,
         d4TrialityOperator_apply_three, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
         Nat.reduceAdd, Nat.add_one_sub_one, ↓reduceIte, Fin.reduceEq, one_ne_zero, zero_ne_one]
       ring
     · omega)

/-- Comparison between the triality root cycle $(\alpha_1, \alpha_3, \alpha_4)$ (`\eqref{eq:b}`)
and `TauCeti.trialityPermD4` (which cycles simple-root indices $0 \mapsto 2 \mapsto 3 \mapsto 0$
and fixes $1$). -/
theorem d4TrialityOperator_simpleRoot_eq_trialityPermD4 (j : Fin 4) :
    d4TrialityOperator (dAffineRoot 3 (by omega) ⟨(j : ℕ) + 1, by omega⟩) =
      dAffineRoot 3 (by omega) ⟨(TauCeti.trialityPermD4 j : ℕ) + 1, by omega⟩ := by
  rcases j with ⟨_ | _ | _ | _ | k, hk⟩
  · have hidx : (⟨(TauCeti.trialityPermD4 ⟨0, hk⟩ : ℕ) + 1, by omega⟩ : Fin 5) = ⟨3, by omega⟩ :=
      Fin.ext (by simp [TauCeti.trialityPermD4_apply_zero])
    rw [hidx]; exact d4TrialityOperator_dAffineRoot.2.2.1
  · have hidx : (⟨(TauCeti.trialityPermD4 ⟨0 + 1, hk⟩ : ℕ) + 1, by omega⟩ : Fin 5) =
        ⟨2, by omega⟩ :=
      Fin.ext (by simp [TauCeti.trialityPermD4_apply_one])
    rw [hidx]; exact d4TrialityOperator_dAffineRoot.2.1
  · have hidx : (⟨(TauCeti.trialityPermD4 ⟨0 + 1 + 1, hk⟩ : ℕ) + 1, by omega⟩ : Fin 5) =
        ⟨4, by omega⟩ :=
      Fin.ext (by simp [TauCeti.trialityPermD4_apply_two])
    rw [hidx]; exact d4TrialityOperator_dAffineRoot.2.2.2.1
  · have hidx : (⟨(TauCeti.trialityPermD4 ⟨0 + 1 + 1 + 1, hk⟩ : ℕ) + 1, by omega⟩ : Fin 5) =
        ⟨1, by omega⟩ :=
      Fin.ext (by simp [TauCeti.trialityPermD4_apply_three])
    rw [hidx]; exact d4TrialityOperator_dAffineRoot.2.2.2.2
  · omega

/-- Invariance of the $\mathbf{D}_4^{(1)}$ ATFT Hamiltonian density under the triality
transformation $(\mathbf{q}, \mathbf{p}) \mapsto (\mathcal{W}^\# \mathbf{q},
\mathcal{W}^\# \mathbf{p})$. -/
theorem d4AffineHamiltonianDensity_triality_invariant (q p : EuclideanSpace ℝ (Fin 4)) :
    atftRawHamiltonianDensity (dAffineRoot 3 (by omega)) (dAffineMark 3)
      (d4TrialityOperator q, d4TrialityOperator p) =
      atftRawHamiltonianDensity (dAffineRoot 3 (by omega)) (dAffineMark 3) (q, p) := by
  rw [d4AffineHamiltonianDensity_eq, d4AffineHamiltonianDensity_eq]
  simp only [d4TrialityOperator_apply_zero, d4TrialityOperator_apply_one,
    d4TrialityOperator_apply_two, d4TrialityOperator_apply_three]
  have hkin : (1 / 2 : ℝ) *
      (((1 / 2 : ℝ) * (p 0 + p 1 + p 2 + p 3)) ^ 2 +
        ((1 / 2 : ℝ) * (p 0 + p 1 - p 2 - p 3)) ^ 2 +
        ((1 / 2 : ℝ) * (p 0 - p 1 + p 2 - p 3)) ^ 2 +
        ((1 / 2 : ℝ) * (-p 0 + p 1 + p 2 - p 3)) ^ 2) =
      (1 / 2 : ℝ) * ((p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2 + (p 3) ^ 2) := by ring
  have ha1 : 2 * ((1 / 2 : ℝ) * (q 0 + q 1 - q 2 - q 3) -
      (1 / 2 : ℝ) * (q 0 + q 1 + q 2 + q 3)) = -2 * (q 2 + q 3) := by ring
  have ha2 : 2 * ((1 / 2 : ℝ) * (q 0 - q 1 + q 2 - q 3) -
      (1 / 2 : ℝ) * (q 0 + q 1 - q 2 - q 3)) = 2 * (q 2 - q 1) := by ring
  have ha3 : 2 * ((1 / 2 : ℝ) * (-q 0 + q 1 + q 2 - q 3) -
      (1 / 2 : ℝ) * (q 0 - q 1 + q 2 - q 3)) = 2 * (q 1 - q 0) := by ring
  have ha4 : -2 * ((1 / 2 : ℝ) * (q 0 - q 1 + q 2 - q 3) +
      (1 / 2 : ℝ) * (-q 0 + q 1 + q 2 - q 3)) = 2 * (q 3 - q 2) := by ring
  have ha0 : 2 * ((1 / 2 : ℝ) * (q 0 + q 1 + q 2 + q 3) +
      (1 / 2 : ℝ) * (q 0 + q 1 - q 2 - q 3)) = 2 * (q 0 + q 1) := by ring
  rw [hkin, ha1, ha2, ha3, ha4, ha0]
  ring

/-! ### Averaged Roots and Kac Marks of $\mathbf{G}_2^{(1)}$ (`main.tex:689-697`) -/

/-- Admissible root system $\{\beta_0, \beta_1, \beta_2\} \subset \mathbb{E}^4$ of
$\mathbf{G}_2^{(1)}$ obtained by $\mathbb{Z}_3$-averaging the $\mathbf{D}_4^{(1)}$ roots
(`main.tex:689-692`, indexed by `Fin 3` in order $\beta_0, \beta_1, \beta_2$):
$\beta_0 = -(e_1 + e_2)$, $\beta_1 = \frac{1}{3}(e_1 - e_2 + 2e_3)$, and
$\beta_2 = e_2 - e_3$. -/
noncomputable def g2AffineRoot (k : Fin 3) : EuclideanSpace ℝ (Fin 4) :=
  match k with
  | 0 => -(stdBasisVec 4 0 + stdBasisVec 4 1)
  | 1 => (1 / 3 : ℝ) • (stdBasisVec 4 0 - stdBasisVec 4 1 + (2 : ℝ) • stdBasisVec 4 2)
  | 2 => stdBasisVec 4 1 - stdBasisVec 4 2

/-- The $\mathbb{Z}_3$ orbit average $\frac{1}{3}(\alpha_1 + \mathcal{W}^\#(\alpha_1) +
(\mathcal{W}^\#)^2(\alpha_1))$ equals $\beta_1 = \frac{1}{3}(e_1 - e_2 + 2e_3)$
(`main.tex:691`). -/
theorem g2AffineRoot_one_eq_orbit_average :
    (1 / 3 : ℝ) •
      (dAffineRoot 3 (by omega) ⟨1, by omega⟩ +
        d4TrialityOperator (dAffineRoot 3 (by omega) ⟨1, by omega⟩) +
        d4TrialityOperator (d4TrialityOperator (dAffineRoot 3 (by omega) ⟨1, by omega⟩))) =
      g2AffineRoot 1 := by
  have ha1 : dAffineRoot 3 (by omega) ⟨1, by omega⟩ = stdBasisVec 4 0 - stdBasisVec 4 1 :=
    dAffineRoot_of_pos_le 3 (by omega) ⟨1, by omega⟩ (by simp) (by simp)
  rw [ha1]
  ext i
  rcases i with ⟨_ | _ | _ | _ | k, hk⟩
  · simp [g2AffineRoot, stdBasisVec_apply]
  · simp [g2AffineRoot, stdBasisVec_apply]
  · simp [g2AffineRoot, stdBasisVec_apply]; norm_num
  · simp [g2AffineRoot, stdBasisVec_apply]; norm_num
  · omega

/-- Kac marks $(n_0, n_1, n_2) = (1, 3, 2)$ of $\mathbf{G}_2^{(1)}$ (with $n_1 = 3$ on the short
root $\beta_1$ and $n_2 = 2$ on the long root $\beta_2$). -/
def g2AffineMark (k : Fin 3) : ℝ :=
  match k with
  | 0 => 1
  | 1 => 3
  | 2 => 2

/-- Null-root relation $\beta_0 + 3\beta_1 + 2\beta_2 = 0$ (`\eqref{eq:n_k}`) for
$\mathbf{G}_2^{(1)}$. -/
theorem sum_g2AffineMark_smul_g2AffineRoot :
    ∑ k : Fin 3, g2AffineMark k • g2AffineRoot k = 0 := by
  rw [Fin.sum_univ_three]
  ext i
  rcases i with ⟨_ | _ | _ | _ | k, hk⟩
  · simp [g2AffineMark, g2AffineRoot, stdBasisVec_apply]
  · simp [g2AffineMark, g2AffineRoot, stdBasisVec_apply]; norm_num
  · simp [g2AffineMark, g2AffineRoot, stdBasisVec_apply]
  · simp [g2AffineMark, g2AffineRoot, stdBasisVec_apply]
  · omega

/-- Squared norms and inner products of $\{\beta_0, \beta_1, \beta_2\}$ confirming the
$\mathbf{G}_2^{(1)}$ Cartan matrix (`Figure 2(b)`):
$|\beta_0|^2 = |\beta_2|^2 = 2$, $|\beta_1|^2 = 2/3$ (long-to-short squared length ratio $3 : 1$),
$A_{02} = A_{20} = -1$, $A_{21} = -1$, $A_{12} = -3$, and $A_{01} = A_{10} = 0$. -/
theorem g2AffineRoot_cartan_pairings :
    ⟪g2AffineRoot 0, g2AffineRoot 0⟫ = 2 ∧
    ⟪g2AffineRoot 2, g2AffineRoot 2⟫ = 2 ∧
    ⟪g2AffineRoot 1, g2AffineRoot 1⟫ = 2 / 3 ∧
    (2 * ⟪g2AffineRoot 0, g2AffineRoot 2⟫) / ⟪g2AffineRoot 0, g2AffineRoot 0⟫ = -1 ∧
    (2 * ⟪g2AffineRoot 2, g2AffineRoot 0⟫) / ⟪g2AffineRoot 2, g2AffineRoot 2⟫ = -1 ∧
    (2 * ⟪g2AffineRoot 2, g2AffineRoot 1⟫) / ⟪g2AffineRoot 2, g2AffineRoot 2⟫ = -1 ∧
    (2 * ⟪g2AffineRoot 1, g2AffineRoot 2⟫) / ⟪g2AffineRoot 1, g2AffineRoot 1⟫ = -3 ∧
    ⟪g2AffineRoot 0, g2AffineRoot 1⟫ = 0 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_four,
    g2AffineRoot, stdBasisVec_apply, PiLp.neg_apply, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul]
  norm_num

/-! ### Fixed-Point Subspace of $\mathcal{W}^\#$ and $\mathbf{D}_4^{(1)} \to \mathbf{G}_2^{(1)}$ -/

/-- Characterization of the $\mathcal{W}^\#$-invariant subspace $\ker(\mathcal{W}^\# -
\mathrm{id}) \subset \mathbb{E}^4$: $\mathcal{W}^\#(\mathbf{q}) = \mathbf{q}$ holds if and only
if $q_4 = 0$ and $-q_1 + q_2 + q_3 = 0$ (`main.tex:697`). -/
theorem d4TrialityOperator_fixed_iff (q : EuclideanSpace ℝ (Fin 4)) :
    d4TrialityOperator q = q ↔ q 3 = 0 ∧ -q 0 + q 1 + q 2 = 0 := by
  constructor
  · intro h
    have hq0 : d4TrialityOperator q 0 = q 0 := congrFun (congrArg WithLp.ofLp h) 0
    have hq3 : d4TrialityOperator q 3 = q 3 := congrFun (congrArg WithLp.ofLp h) 3
    rw [d4TrialityOperator_apply_zero] at hq0
    rw [d4TrialityOperator_apply_three] at hq3
    constructor <;> linarith
  · rintro ⟨hq3, htr⟩
    ext i
    rcases i with ⟨_ | _ | _ | _ | k, hk⟩
    · simp; linarith
    · simp; linarith
    · simp; linarith
    · simp; linarith
    · omega

/-- Explicit coordinate expansion of the $\mathbf{G}_2^{(1)}$ ATFT Hamiltonian density
on $\ker(\mathcal{W}^\# - \mathrm{id})$ (`\eqref{eq:Ham-G2}`, with the corrected Kac marks
$n_1 = 3$ and $n_2 = 2$). -/
theorem g2AffineHamiltonianDensity_eq (q p : EuclideanSpace ℝ (Fin 4)) (hp3 : p 3 = 0) :
    atftRawHamiltonianDensity g2AffineRoot g2AffineMark (q, p) =
      (1 / 2 : ℝ) * ((p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2) +
        Real.exp (-2 * ⟪g2AffineRoot 0, q⟫) +
        3 * Real.exp (-2 * ⟪g2AffineRoot 1, q⟫) +
        2 * Real.exp (-2 * ⟪g2AffineRoot 2, q⟫) := by
  rw [atftRawHamiltonianDensity_def, Fin.sum_univ_three]
  have hkin : (1 / 2 : ℝ) * ⟪p, p⟫ =
      (1 / 2 : ℝ) * ((p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_four, hp3, sq]
  rw [hkin]
  simp only [g2AffineMark, one_mul]
  ring

/-- Restriction of the $\mathbf{D}_4^{(1)}$ ATFT Hamiltonian density onto the $\mathcal{W}^\#$-
invariant subspace $\ker(\mathcal{W}^\# - \mathrm{id})$ yields the $\mathbf{G}_2^{(1)}$ ATFT
Hamiltonian density (`\eqref{eq:Ham-G2}`, Proposition 1 `\eqref{eq:c}`). -/
theorem d4TrialityHamiltonianDensity_eq_g2Affine (q p : EuclideanSpace ℝ (Fin 4))
    (hq : d4TrialityOperator q = q) (hp : d4TrialityOperator p = p) :
    atftRawHamiltonianDensity (dAffineRoot 3 (by omega)) (dAffineMark 3) (q, p) =
      atftRawHamiltonianDensity g2AffineRoot g2AffineMark (q, p) := by
  obtain ⟨hq3, htr⟩ := (d4TrialityOperator_fixed_iff q).mp hq
  obtain ⟨hp3, _⟩ := (d4TrialityOperator_fixed_iff p).mp hp
  rw [d4AffineHamiltonianDensity_eq, g2AffineHamiltonianDensity_eq q p hp3]
  have hb0 : -2 * ⟪g2AffineRoot 0, q⟫ = 2 * (q 0 + q 1) := by
    simp [g2AffineRoot, inner_neg_left, inner_add_left, inner_stdBasisVec_left]
    ring
  have hb1 : -2 * ⟪g2AffineRoot 1, q⟫ = -2 * q 2 := by
    simp [g2AffineRoot, real_inner_smul_left, inner_add_left, inner_sub_left,
      inner_stdBasisVec_left]
    linarith
  have hb2 : -2 * ⟪g2AffineRoot 2, q⟫ = 2 * (q 2 - q 1) := by
    simp [g2AffineRoot, inner_sub_left, inner_stdBasisVec_left]
    ring
  rw [hb0, hb1, hb2]
  have he1 : 2 * (q 1 - q 0) = -2 * q 2 := by linarith
  have he3 : 2 * (q 3 - q 2) = -2 * q 2 := by linarith
  have he4 : -2 * (q 2 + q 3) = -2 * q 2 := by linarith
  rw [he1, he3, he4, hp3]
  ring

/-! ### Proposition 1 (`\eqref{eq:rhf}`, `\eqref{eq:c}`) and Non-Vacuity Checks -/

/-- **Proposition 1** (`main.tex:700-711`, `\eqref{eq:rhf}`, `\eqref{eq:c}`):
1. Restricting the $\mathbb{Z}_2$-twisted RHF of $\mathbf{D}_{r+1}^{(1)}$ ($r \ge 3$) onto
   $\mathbb{E}_+$ yields $\mathcal{H}_{\mathbf{B}_r^{(1)}}$.
2. For $r = 3$, restricting the $\mathbb{Z}_2$-twisted RHF of $\mathbf{D}_4^{(1)}$ onto
   $\mathbb{E}_+$ yields $\mathcal{H}_{\mathbf{B}_3^{(1)}}$.
3. Restricting $\mathbf{D}_4^{(1)}$ onto the fixed-point subspace of the $\mathbb{Z}_3$
   triality outer automorphism $\mathcal{W}^\#$ yields $\mathcal{H}_{\mathbf{G}_2^{(1)}}$. -/
theorem proposition_1_rhf_reductions :
    (∀ (r : ℕ) (hr : 3 ≤ r) (qPlus pPlus : EuclideanSpace ℝ (Fin r)),
      complexifiedHamiltonianDensity (dAffineRoot r (by omega)) (dAffineMark r)
        ((embedBPlus r qPlus, embedBPlus r pPlus), (0, 0)) =
        atftRawHamiltonianDensity (bAffineRoot r (by omega)) (bAffineMark r) (qPlus, pPlus)) ∧
    (∀ (qPlus pPlus : EuclideanSpace ℝ (Fin 3)),
      complexifiedHamiltonianDensity (dAffineRoot 3 (by omega)) (dAffineMark 3)
        ((embedBPlus 3 qPlus, embedBPlus 3 pPlus), (0, 0)) =
        atftRawHamiltonianDensity (bAffineRoot 3 (by omega)) (bAffineMark 3) (qPlus, pPlus)) ∧
    (∀ (q p : EuclideanSpace ℝ (Fin 4)),
      d4TrialityOperator q = q → d4TrialityOperator p = p →
        atftRawHamiltonianDensity (dAffineRoot 3 (by omega)) (dAffineMark 3) (q, p) =
          atftRawHamiltonianDensity g2AffineRoot g2AffineMark (q, p)) :=
  ⟨fun r hr qPlus pPlus ↦ dExternalRHFHamiltonianDensity_restrict_eq_bAffine r hr qPlus pPlus,
   d4ExternalRHFHamiltonianDensity_restrict_eq_b3Affine,
   d4TrialityHamiltonianDensity_eq_g2Affine⟩

/-- Non-vacuity witness showing that all hypotheses of Proposition 1 are jointly satisfied on
non-zero phase-space configurations in both the $\mathbb{Z}_2$ RHF subspace and the
$\mathbb{Z}_3$ triality fixed-point subspace. -/
theorem proposition_1_nonvacuous :
    (∃ (qPlus pPlus : EuclideanSpace ℝ (Fin 3)) (qMinus pMinus : ℝ),
      qPlus ≠ 0 ∧ qMinus ≠ 0 ∧
        IsInRHFSubspace (dExternalInvolution 3)
          ((embedBPlus 3 qPlus, embedBPlus 3 pPlus),
            (embedBMinus 3 qMinus, embedBMinus 3 pMinus))) ∧
    (∃ q : EuclideanSpace ℝ (Fin 4), q ≠ 0 ∧ d4TrialityOperator q = q) := by
  refine ⟨⟨stdBasisVec 3 0, stdBasisVec 3 1, 1, 1, ?_, one_ne_zero,
      isInRHFSubspace_dExternalInvolution 3 _ _ 1 1⟩,
    ⟨WithLp.toLp 2 ![2, 1, 1, 0], ?_, ?_⟩⟩
  · intro h
    have h0 := congrFun (congrArg WithLp.ofLp h) 0
    simp [stdBasisVec_apply] at h0
  · intro h
    have h0 := congrFun (congrArg WithLp.ofLp h) 0
    simp at h0
  · rw [d4TrialityOperator_fixed_iff]
    simp
    norm_num

end Papers.arxiv_2401_18027
