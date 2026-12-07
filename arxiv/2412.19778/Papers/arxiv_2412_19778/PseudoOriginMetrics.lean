module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Viktor Mirjanić and Challenger Mishra, "Symbolic Approximations to Ricci-flat Metrics Via Extrinsic
Symmetries of Calabi-Yau Hypersurfaces", arXiv:2412.19778 (v2), https://arxiv.org/abs/2412.19778.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2412_19778.FermatHypersurfaces
public import Papers.arxiv_2412_19778.FubiniStudyPullback

import Papers.arxiv_2412_19778.DeterminantAndWirtinger
import Papers.arxiv_2412_19778.ExtrinsicSymmetries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Symmetry Graph Automorphisms and Exact Metrics on Pseudo-Origins

Formalization of Section 6.1 (Propositions 6.4 and 6.7) and
symmetry-graph automorphism converses from Viktor Mirjanić and Challenger Mishra, *"Symbolic
Approximations to Ricci-flat Metrics Via Extrinsic Symmetries of Calabi-Yau Hypersurfaces"*
(`arXiv:2412.19778v2`):

## Source correspondence (`arXiv:2412.19778v2`)

1. **Equimodular locus nonemptiness and symmetry-graph automorphism groups** (§3.1, §6):
   - `equimodularVec`, `equimodularPoint`, `equimodularPoint_isEquimodular`,
     `equimodularLocus_nonempty`: explicit root-of-unity points on the equimodular locus
     `|Z₀| = |Z₁| = … = |Zₙ|` of `fermatHypersurface n` for all `1 ≤ n`.
   - `k3SymmetryGraphAutEquiv`, `tianYauSymmetryGraphAutEquiv`: full bijective
     characterizations of `Aut(k3SymmetryGraph) ≃ S₄` (`fig:k3_graph_sym`) and
     `Aut(tianYauSymmetryGraph) ≃ S₄ × S₂` (`fig:tian_graph_sym`).
2. **Exact metric on pseudo-origins** (§6.1, Proposition 6.4):
   - `pseudo_origin_metric_eq_scalar_one`, `pseudo_origin_flat_metric`: any positive-definite
     Hermitian metric on the `d`-dimensional tangent space at a pseudo-origin invariant under the
     toric `ℤ_{n+1}^d` and permutation `S_d` stabilizer and satisfying `det g_fl = κ / (n + 1)²`
     equals `λ I_d` with `λ = (κ / (n + 1)²)^{1 / d}`.
3. **Zero-parameter `s₂` fit on pseudo-origins** (§6.1, Proposition 6.7):
   - `affineS2`, `wirtHessian`, `pullback_sqrt_alpha_s2_metric`, `pullback_const_sqrt_s2_metric`:
     the pulled-back metric of `φ = √(α s₂)` at a pseudo-origin is `(1/(2π) - √(2α)/4) I_d`
     (and `(1/(2π) - (√2/4) c) I_d` for `φ = c √s₂`), matching `λ I_d` iff
     `c = √2 (1/π - 2λ)` (`φ = (1/π - 2λ) √(2 s₂)`).

## Formalization notes

In `body.tex:761-764`, Proposition 6.7 writes `α` in place of `√α` in the pseudo-origin metric
formula for `φ = √(α s₂)`; `not_zero_param_fit_unrooted_alpha` refutes the unrooted expression,
and `pullback_sqrt_alpha_s2_metric`, `zero_param_fit_alpha_iff` state the exact `√α` identity.
-/

public section
noncomputable section

open Filter Finset Function Matrix MvPolynomial Projectivization Set Topology
open scoped ComplexConjugate ComplexOrder ContDiff LinearAlgebra.Projectivization Manifold
open scoped Matrix MatrixGroups Topology

namespace Papers.arxiv_2412_19778

/-! ### Part 1: Equimodular Locus Nonemptiness & Graph Automorphism Equivalences -/

section EquimodularAndGraphs

private lemma exp_two_pi_mul_I_mul_ne_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) ≠ 1 := by
  intro h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨k, hk⟩ := h
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hxk : (x : ℂ) = (k : ℂ) := by
    apply mul_left_cancel₀ hpi
    linear_combination hk
  have hxr : x = (k : ℝ) := Complex.ofReal_injective (by simpa using hxk)
  rcases le_or_gt k 0 with hk0 | hk1
  · have : (k : ℝ) ≤ 0 := Int.cast_nonpos.mpr hk0
    linarith
  · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    linarith

/-- Explicit equimodular homogeneous vector `Z_k = exp(2πi k / (n + 1)²)` for `k : Fin (n + 1)`. -/
@[expose] def equimodularVec (n : ℕ) : Fin (n + 1) → ℂ :=
  fun k ↦ Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) / ((n + 1 : ℕ) : ℂ) ^ 2)

private lemma equimodularVec_ne_zero (n : ℕ) : equimodularVec n ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp [equimodularVec] at h0

/-- Every entry of `equimodularVec n` has unit modulus. -/
theorem norm_equimodularVec (n : ℕ) (k : Fin (n + 1)) : ‖equimodularVec n k‖ = 1 := by
  dsimp only [equimodularVec]
  have harg : 2 * Real.pi * Complex.I * (k.val : ℂ) / ((n + 1 : ℕ) : ℂ) ^ 2 =
      ((2 * Real.pi * (k.val : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma sum_equimodularVec_pow (n : ℕ) (hn : 1 ≤ n) :
    ∑ k : Fin (n + 1), (equimodularVec n k) ^ (n + 1) = 0 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((1 / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ))
  have hn0 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hζ_ne : ζ ≠ 1 := by
    refine exp_two_pi_mul_I_mul_ne_one (by positivity) ?_
    rw [div_lt_one (by positivity)]
    exact_mod_cast (by omega : 1 < n + 1)
  have hζ_pow : ζ ^ (n + 1) = 1 := by
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    have hmul : ((n + 1 : ℕ) : ℂ) *
        (2 * Real.pi * Complex.I * ((1 / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ)) =
        2 * Real.pi * Complex.I := by
      push_cast; field_simp [hn0]
    rw [hmul, Complex.exp_two_pi_mul_I]
  have hterm (k : Fin (n + 1)) : (equimodularVec n k) ^ (n + 1) = ζ ^ k.val := by
    dsimp only [equimodularVec, ζ]
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp [hn0]
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ ζ ^ k)]
  have hgeom := mul_geom_sum ζ (n + 1)
  rw [hζ_pow, sub_self] at hgeom
  exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hζ_ne)

/-- Explicit equimodular point `[equimodularVec n]` on `fermatHypersurface n`. -/
def equimodularPoint (n : ℕ) : ℙ ℂ (Fin (n + 1) → ℂ) :=
  Projectivization.mk ℂ (equimodularVec n) (equimodularVec_ne_zero n)

/-- For `1 ≤ n`, `equimodularPoint n` lies on `fermatHypersurface n` and satisfies
`IsEquimodular`. -/
theorem equimodularPoint_isEquimodular (n : ℕ) (hn : 1 ≤ n) :
    IsEquimodular (equimodularPoint n) :=
  ⟨(mem_fermatHypersurface_mk_iff _ _).mpr (sum_equimodularVec_pow n hn),
    equimodularVec n, equimodularVec_ne_zero n, rfl,
    fun i j ↦ by rw [norm_equimodularVec, norm_equimodularVec]⟩

/-- For `1 ≤ n`, the equimodular locus of `fermatHypersurface n` is nonempty. -/
theorem equimodularLocus_nonempty (n : ℕ) (hn : 1 ≤ n) :
    {p : ℙ ℂ (Fin (n + 1) → ℂ) | IsEquimodular p}.Nonempty :=
  ⟨equimodularPoint n, equimodularPoint_isEquimodular n hn⟩

/-- Full automorphism equivalence `Aut(k3SymmetryGraph) ≃ S₄`. -/
@[expose] def k3SymmetryGraphAutEquiv :
    (k3SymmetryGraph ≃g k3SymmetryGraph) ≃ Equiv.Perm (Fin 4) where
  toFun e := e.toEquiv
  invFun σ := { toEquiv := σ, map_rel_iff' := σ.injective.ne_iff }
  left_inv e := by ext x; rfl
  right_inv σ := by ext x; rfl

theorem k3SymmetryGraph_aut_equiv_refl :
    k3SymmetryGraphAutEquiv SimpleGraph.Iso.refl = Equiv.refl (Fin 4) := rfl

theorem k3SymmetryGraph_aut_equiv_comp (e₁ e₂ : k3SymmetryGraph ≃g k3SymmetryGraph) :
    k3SymmetryGraphAutEquiv (e₁.comp e₂) =
      (k3SymmetryGraphAutEquiv e₂).trans (k3SymmetryGraphAutEquiv e₁) := rfl

private lemma tianYauSymmetryGraph_same_factor_iff_common_neighbor {u v : Fin 8}
    (hadj : tianYauSymmetryGraph.Adj u v) :
    (tianYauIdxEquiv.symm u).2 = (tianYauIdxEquiv.symm v).2 ↔
      ∃ w : Fin 8, tianYauSymmetryGraph.Adj u w ∧ tianYauSymmetryGraph.Adj w v := by
  have hfin4 (a b : Fin 4) (hab : a ≠ b) : ∃ k : Fin 4, k ≠ a ∧ k ≠ b := by
    fin_cases a <;> fin_cases b <;>
      first
      | exact absurd rfl hab
      | exact ⟨0, by decide, by decide⟩
      | exact ⟨1, by decide, by decide⟩
      | exact ⟨2, by decide, by decide⟩
  have hfin2 (b1 b2 b3 : Fin 2) (h12 : b1 ≠ b2) (h23 : b2 ≠ b3) : b1 = b3 := by
    fin_cases b1 <;> fin_cases b2 <;> fin_cases b3 <;> simp_all
  rcases hadj with ⟨hb, hi⟩ | ⟨hb, hi⟩
  · refine ⟨fun _ ↦ ?_, fun _ ↦ hb⟩
    obtain ⟨k, hku, hkv⟩ := hfin4 _ _ hi
    refine ⟨tianYauIdxEquiv (k, (tianYauIdxEquiv.symm u).2), ?_, ?_⟩
    · left; exact ⟨by simp, by simpa using hku.symm⟩
    · left; exact ⟨by simp [hb], by simpa using hkv⟩
  · refine ⟨fun h ↦ absurd h hb, ?_⟩
    rintro ⟨w, hw1, hw2⟩
    rcases hw1 with ⟨h1b, h1i⟩ | ⟨h1b, h1i⟩ <;> rcases hw2 with ⟨h2b, h2i⟩ | ⟨h2b, h2i⟩
    · exact absurd (h1b.trans h2b) hb
    · exact absurd (hi.trans h2i.symm) h1i
    · exact absurd (h1i.symm.trans hi) h2i
    · exact absurd (hfin2 _ _ _ h1b h2b) hb

private lemma tianYauSymmetryGraph_iso_second_imp
    (e : tianYauSymmetryGraph ≃g tianYauSymmetryGraph) {x y : Fin 8}
    (hxy : (tianYauIdxEquiv.symm x).2 = (tianYauIdxEquiv.symm y).2) :
    (tianYauIdxEquiv.symm (e x)).2 = (tianYauIdxEquiv.symm (e y)).2 := by
  by_cases hix : (tianYauIdxEquiv.symm x).1 = (tianYauIdxEquiv.symm y).1
  · have : x = y := tianYauIdxEquiv.symm.injective (Prod.ext hix hxy)
    subst this; rfl
  · have hadj : tianYauSymmetryGraph.Adj x y := Or.inl ⟨hxy, hix⟩
    have hadj' : tianYauSymmetryGraph.Adj (e x) (e y) := e.map_rel_iff.mpr hadj
    rw [tianYauSymmetryGraph_same_factor_iff_common_neighbor hadj']
    obtain ⟨w, hw1, hw2⟩ := (tianYauSymmetryGraph_same_factor_iff_common_neighbor hadj).mp hxy
    exact ⟨e w, e.map_rel_iff.mpr hw1, e.map_rel_iff.mpr hw2⟩

private lemma tianYauSymmetryGraph_iso_first_imp
    (e : tianYauSymmetryGraph ≃g tianYauSymmetryGraph) {x y : Fin 8}
    (hxy : (tianYauIdxEquiv.symm x).1 = (tianYauIdxEquiv.symm y).1) :
    (tianYauIdxEquiv.symm (e x)).1 = (tianYauIdxEquiv.symm (e y)).1 := by
  by_cases hbx : (tianYauIdxEquiv.symm x).2 = (tianYauIdxEquiv.symm y).2
  · have : x = y := tianYauIdxEquiv.symm.injective (Prod.ext hxy hbx)
    subst this; rfl
  · have hadj : tianYauSymmetryGraph.Adj x y := Or.inr ⟨hbx, hxy⟩
    have hadj' : tianYauSymmetryGraph.Adj (e x) (e y) := e.map_rel_iff.mpr hadj
    rcases hadj' with ⟨hbe, _⟩ | ⟨_, hie⟩
    · have h1 := tianYauSymmetryGraph_iso_second_imp e.symm hbe
      simp only [RelIso.symm_apply_apply] at h1
      exact absurd h1 hbx
    · exact hie

/-- Full automorphism equivalence `Aut(tianYauSymmetryGraph) ≃ S₄ × S₂`. -/
@[expose] def tianYauSymmetryGraphAutEquiv :
    (tianYauSymmetryGraph ≃g tianYauSymmetryGraph) ≃ Equiv.Perm (Fin 4) × Equiv.Perm (Fin 2) where
  toFun e :=
    let σ : Equiv.Perm (Fin 4) :=
      { toFun := fun i ↦ (tianYauIdxEquiv.symm (e (tianYauIdxEquiv (i, 0)))).1
        invFun := fun i ↦ (tianYauIdxEquiv.symm (e.symm (tianYauIdxEquiv (i, 0)))).1
        left_inv := fun i ↦ by
          have h1 := tianYauSymmetryGraph_iso_first_imp e.symm
            (x := e (tianYauIdxEquiv (i, 0)))
            (y := tianYauIdxEquiv ((tianYauIdxEquiv.symm (e (tianYauIdxEquiv (i, 0)))).1, 0))
            (by simp)
          simpa using h1.symm
        right_inv := fun i ↦ by
          have h1 := tianYauSymmetryGraph_iso_first_imp e
            (x := e.symm (tianYauIdxEquiv (i, 0)))
            (y := tianYauIdxEquiv ((tianYauIdxEquiv.symm (e.symm (tianYauIdxEquiv (i, 0)))).1, 0))
            (by simp)
          simpa using h1.symm }
    let τ : Equiv.Perm (Fin 2) :=
      { toFun := fun b ↦ (tianYauIdxEquiv.symm (e (tianYauIdxEquiv (0, b)))).2
        invFun := fun b ↦ (tianYauIdxEquiv.symm (e.symm (tianYauIdxEquiv (0, b)))).2
        left_inv := fun b ↦ by
          have h1 := tianYauSymmetryGraph_iso_second_imp e.symm
            (x := e (tianYauIdxEquiv (0, b)))
            (y := tianYauIdxEquiv (0, (tianYauIdxEquiv.symm (e (tianYauIdxEquiv (0, b)))).2))
            (by simp)
          simpa using h1.symm
        right_inv := fun b ↦ by
          have h1 := tianYauSymmetryGraph_iso_second_imp e
            (x := e.symm (tianYauIdxEquiv (0, b)))
            (y := tianYauIdxEquiv (0, (tianYauIdxEquiv.symm (e.symm (tianYauIdxEquiv (0, b)))).2))
            (by simp)
          simpa using h1.symm }
    (σ, τ)
  invFun g :=
    { toEquiv := (tianYauIdxEquiv.symm.trans (Equiv.prodCongr g.1 g.2)).trans tianYauIdxEquiv
      map_rel_iff' := by
        intro u v
        simp only [tianYauSymmetryGraph_adj, Equiv.trans_apply, Equiv.symm_apply_apply,
          Equiv.prodCongr_apply]
        dsimp only [Prod.map]
        simp only [g.1.injective.eq_iff, g.2.injective.eq_iff,
          g.1.injective.ne_iff, g.2.injective.ne_iff] }
  left_inv e := by
    refine RelIso.ext fun u ↦ tianYauIdxEquiv.symm.injective ?_
    simp only [RelIso.coe_fn_mk, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodCongr_apply]
    dsimp only [Prod.map]
    refine Prod.ext ?_ ?_
    · simpa using tianYauSymmetryGraph_iso_first_imp e
        (x := tianYauIdxEquiv ((tianYauIdxEquiv.symm u).1, 0)) (y := u) (by simp)
    · simpa using tianYauSymmetryGraph_iso_second_imp e
        (x := tianYauIdxEquiv (0, (tianYauIdxEquiv.symm u).2)) (y := u) (by simp)
  right_inv g := Prod.ext (Equiv.ext fun i ↦ by simp) (Equiv.ext fun b ↦ by simp)

theorem tianYauSymmetryGraph_aut_equiv_refl :
    tianYauSymmetryGraphAutEquiv SimpleGraph.Iso.refl =
      (Equiv.refl (Fin 4), Equiv.refl (Fin 2)) :=
  Prod.ext
    (Equiv.ext fun i ↦ by dsimp only [tianYauSymmetryGraphAutEquiv]; simp)
    (Equiv.ext fun b ↦ by dsimp only [tianYauSymmetryGraphAutEquiv]; simp)

end EquimodularAndGraphs

/-! ### Part 2: Exact Metric on Pseudo-Origins -/

section PseudoOriginMetric

/-- Diagonal toric stabilizer Jacobian `diag(exp(2πi a_k / (n + 1)))` (`n = d + 1`) at a
pseudo-origin. -/
@[expose] def toricStabilizerDiag {d : ℕ} (a : Fin d → ℤ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.diagonal fun k ↦
    Complex.exp (2 * Real.pi * Complex.I * (a k : ℂ) / ((d + 1 + 1 : ℕ) : ℂ))

/-- Coordinate permutation matrix `P_σ` on `Fin d`. -/
@[expose] def permStabilizerMat {d : ℕ} (σ : Equiv.Perm (Fin d)) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j ↦ if σ i = j then 1 else 0

private lemma toricStabilizerDiag_conj_apply {d : ℕ} (a : Fin d → ℤ)
    (g : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) :
    (toricStabilizerDiag a * g * (toricStabilizerDiag a)ᴴ) i j =
      Complex.exp (2 * Real.pi * Complex.I * (a i : ℂ) / ((d + 1 + 1 : ℕ) : ℂ)) *
        g i j *
        star (Complex.exp (2 * Real.pi * Complex.I * (a j : ℂ) / ((d + 1 + 1 : ℕ) : ℂ))) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp [toricStabilizerDiag, Matrix.conjTranspose_apply]
    · intro l _ hli; simp [toricStabilizerDiag, hli.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro k _ hkj; simp [toricStabilizerDiag, Matrix.conjTranspose_apply, hkj.symm]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma permStabilizerMat_conj_apply {d : ℕ} (σ : Equiv.Perm (Fin d))
    (g : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) :
    (permStabilizerMat σ * g * (permStabilizerMat σ)ᴴ) i j = g (σ i) (σ j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ j)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
    · simp [permStabilizerMat, Matrix.conjTranspose_apply]
    · intro l _ hli; simp [permStabilizerMat, hli.symm]
    · intro hi; exact absurd (Finset.mem_univ _) hi
  · intro k _ hkj; simp [permStabilizerMat, Matrix.conjTranspose_apply, hkj.symm]
  · intro hj; exact absurd (Finset.mem_univ _) hj

/-- Matrix symmetry core at a pseudo-origin: for `1 ≤ d` (`n = d + 1`), any positive-definite
Hermitian metric `g : Matrix (Fin d) (Fin d) ℂ` invariant under the toric `ℤ_{n+1}^d` and
permutation `S_d` stabilizer and satisfying `Re(det g) = κ / (n + 1)²` equals `λ • 1` with
`λ = (κ / (n + 1)²)^{1 / d}`. -/
theorem pseudo_origin_metric_eq_scalar_one {d : ℕ} (hd : 1 ≤ d) {κ : ℝ}
    (g : Matrix (Fin d) (Fin d) ℂ) (hg_pos : g.PosDef)
    (hg_toric : ∀ a : Fin d → ℤ,
      toricStabilizerDiag a * g * (toricStabilizerDiag a)ᴴ = g)
    (hg_perm : ∀ σ : Equiv.Perm (Fin d),
      permStabilizerMat σ * g * (permStabilizerMat σ)ᴴ = g)
    (hg_det : g.det.re = κ / ((d + 1 + 1 : ℕ) : ℝ) ^ 2) :
    g = (((κ / ((d + 1 + 1 : ℕ) : ℝ) ^ 2) ^ (1 / (d : ℝ)) : ℝ) : ℂ) •
      (1 : Matrix (Fin d) (Fin d) ℂ) := by
  have hdiag : ∀ i j : Fin d, i ≠ j → g i j = 0 := by
    intro i j hij
    have hinv := congrFun (congrFun (hg_toric (Pi.single i 1)) i) j
    rw [toricStabilizerDiag_conj_apply] at hinv
    simp only [Pi.single_eq_same, Int.cast_one, mul_one,
      Pi.single_eq_of_ne hij.symm, Int.cast_zero, mul_zero, zero_div, Complex.exp_zero,
      star_one] at hinv
    have hexp_ne : Complex.exp (2 * Real.pi * Complex.I / ((d + 1 + 1 : ℕ) : ℂ)) ≠ 1 := by
      have heq : 2 * Real.pi * Complex.I / ((d + 1 + 1 : ℕ) : ℂ) =
          2 * Real.pi * Complex.I * ((1 / ((d + 1 + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
        push_cast; ring
      rw [heq]
      refine exp_two_pi_mul_I_mul_ne_one (by positivity) ?_
      rw [div_lt_one (by positivity)]
      exact_mod_cast (by omega : 1 < d + 1 + 1)
    have hsub :
        (Complex.exp (2 * Real.pi * Complex.I / ((d + 1 + 1 : ℕ) : ℂ)) - 1) * g i j = 0 := by
      linear_combination hinv
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hexp_ne)
  let i0 : Fin d := ⟨0, by omega⟩
  have hconst_diag : ∀ i : Fin d, g i i = g i0 i0 := by
    intro i
    have hinv := congrFun (congrFun (hg_perm (Equiv.swap i0 i)) i0) i0
    rw [permStabilizerMat_conj_apply] at hinv
    simpa using hinv
  have hscalar : g = g i0 i0 • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [hconst_diag i]
    · simp [hij, hdiag i j hij]
  have him : (g i0 i0).im = 0 := by
    have hh := congrFun (congrFun hg_pos.isHermitian.eq i0) i0
    simp only [Matrix.conjTranspose_apply, RCLike.star_def] at hh
    exact Complex.conj_eq_iff_im.mp hh
  have hre_pos : 0 < (g i0 i0).re := by
    have hv : (Pi.single i0 (1 : ℂ) : Fin d → ℂ) ≠ 0 := by
      intro h; have := congrFun h i0; simp at this
    have hp := (RCLike.pos_iff.mp (hg_pos.dotProduct_mulVec_pos hv)).1
    have hquad : star (Pi.single i0 (1 : ℂ)) ⬝ᵥ (g *ᵥ Pi.single i0 (1 : ℂ)) = g i0 i0 := by
      rw [hscalar, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, dotProduct,
        Finset.sum_eq_single i0]
      · simp
      · intro b _ hbi; simp [Pi.single_eq_of_ne hbi]
      · intro hi; exact absurd (Finset.mem_univ i0) hi
    rw [hquad] at hp
    exact hp
  have hg_eq_re : g i0 i0 = ((g i0 i0).re : ℂ) := Complex.ext rfl (by simp [him])
  have hdet_eq : (g i0 i0).re ^ d = κ / ((d + 1 + 1 : ℕ) : ℝ) ^ 2 := by
    have hd_calc : g.det = (((g i0 i0).re ^ d : ℝ) : ℂ) := by
      rw [hscalar, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, hg_eq_re]
      simp [Complex.ofReal_pow]
    rw [← hg_det, hd_calc, Complex.ofReal_re]
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlam : (g i0 i0).re = (κ / ((d + 1 + 1 : ℕ) : ℝ) ^ 2) ^ (1 / (d : ℝ)) := by
    rw [← hdet_eq, ← Real.rpow_natCast, ← Real.rpow_mul hre_pos.le, mul_one_div_cancel hd0,
      Real.rpow_one]
  rw [hscalar, hg_eq_re, hlam]

/-- Affine pseudo-origin coordinate vector `(0, …, 0, ζ) : Fin (d + 1) → ℂ` on the patch
`Z₀ = 1` where `Z_{d + 1} = ζ` is eliminated. -/
@[expose] def affinePseudoOriginVec (d : ℕ) (ζ : ℂ) : Fin (d + 1) → ℂ :=
  Fin.snoc 0 ζ

@[simp, grind =]
theorem affinePseudoOriginVec_castSucc {d : ℕ} (ζ : ℂ) (i : Fin d) :
    affinePseudoOriginVec d ζ (Fin.castSucc i) = 0 := by
  simp [affinePseudoOriginVec]

@[simp, grind =]
theorem affinePseudoOriginVec_last (d : ℕ) (ζ : ℂ) :
    affinePseudoOriginVec d ζ (Fin.last d) = ζ := by
  simp [affinePseudoOriginVec]

/-- Prepending `1` to an affine coordinate vector produces a nonzero homogeneous vector. -/
theorem finCons_one_ne_zero {n : ℕ} (v : Fin n → ℂ) :
    Fin.cons (α := fun _ ↦ ℂ) (1 : ℂ) v ≠ 0 := by
  intro h; have h0 := congrFun h 0; simp at h0

/-- For `ζ^{d + 2} = -1`, `Fin.cons 1 (affinePseudoOriginVec d ζ)` lies on the Fermat
hypersurface `Q_{d + 1} = 0`. -/
theorem eval_cons_affinePseudoOriginVec_fermatPoly {d : ℕ} {ζ : ℂ} (hζ : ζ ^ (d + 2) = -1) :
    MvPolynomial.eval (Fin.cons 1 (affinePseudoOriginVec d ζ)) (fermatPoly (d + 1)) = 0 := by
  rw [eval_fermatPoly, Fin.sum_univ_succ, Fin.cons_zero, one_pow, Fin.sum_univ_castSucc]
  simp only [Fin.cons_succ, affinePseudoOriginVec_castSucc, affinePseudoOriginVec_last,
    zero_pow (Nat.succ_ne_zero (d + 1)), Finset.sum_const_zero, zero_add]
  linear_combination hζ

/-- For `ζ^{d + 2} = -1`, `[1 : 0 : … : 0 : ζ]` satisfies `IsPseudoOrigin`. -/
theorem mk_cons_affinePseudoOriginVec_isPseudoOrigin {d : ℕ} {ζ : ℂ} (hζ : ζ ^ (d + 2) = -1) :
    IsPseudoOrigin (Projectivization.mk ℂ
      (Fin.cons (α := fun _ ↦ ℂ) 1 (affinePseudoOriginVec d ζ)) (finCons_one_ne_zero _)) := by
  refine ⟨(mem_fermatHypersurface_mk_iff _ _).mpr
      ((eval_fermatPoly _ _).symm.trans (eval_cons_affinePseudoOriginVec_fermatPoly hζ)),
    Fin.cons (α := fun _ ↦ ℂ) 1 (affinePseudoOriginVec d ζ), finCons_one_ne_zero _, rfl,
    0, (Fin.last d).succ, (Fin.succ_ne_zero _).symm, fun k hk0 hklast ↦ ?_⟩
  revert hk0 hklast
  refine Fin.cases ?_ (fun j ↦ ?_) k
  · intro hk0 _; exact absurd rfl hk0
  · refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · intro _ hklast; exact absurd rfl hklast
    · intro _ _; simp

private lemma pderiv_fermatPoly_eq (n : ℕ) (j : Fin (n + 1)) :
    MvPolynomial.pderiv j (fermatPoly n) =
      MvPolynomial.C ((n + 1 : ℕ) : ℂ) * MvPolynomial.X j ^ n := by
  classical
  rw [fermatPoly_def, map_sum, Finset.sum_eq_single j]
  · rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self]; simp
  · intro i _ hij
    rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X, Pi.single_eq_of_ne hij]; simp
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma norm_eq_one_of_pow_eq_neg_one {m : ℕ} (hm : 1 ≤ m) {ζ : ℂ} (hζ : ζ ^ m = -1) :
    ‖ζ‖ = 1 := by
  have h1 : ‖ζ‖ ^ m = 1 := by
    rw [← norm_pow ζ m, hζ, norm_neg, norm_one]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hlt' : ‖ζ‖ ^ m < (1 : ℝ) ^ m := pow_lt_pow_left₀ hlt (norm_nonneg ζ) (by omega)
    rw [one_pow] at hlt'
    linarith
  · have hgt' : (1 : ℝ) ^ m < ‖ζ‖ ^ m := pow_lt_pow_left₀ hgt zero_le_one (by omega)
    rw [one_pow] at hgt'
    linarith

/-- On a pseudo-origin `Z = (1, 0, …, 0, ζ)` (`ζ^{d + 2} = -1`), the denominator gradient norm
squared `‖∂Q_{d + 1}/∂Z_{d + 1}(Z)‖²` equals `(n + 1)²` (`n = d + 1`), giving `κ / (n + 1)²`. -/
theorem pderiv_last_affinePseudoOriginVec_norm_sq {d : ℕ} {ζ : ℂ} (hζ : ζ ^ (d + 2) = -1) :
    ‖MvPolynomial.eval (Fin.cons 1 (affinePseudoOriginVec d ζ))
      (MvPolynomial.pderiv (Fin.last d).succ (fermatPoly (d + 1)))‖ ^ 2 =
      ((d + 1 + 1 : ℕ) : ℝ) ^ 2 := by
  have hnorm : ‖ζ‖ = 1 := norm_eq_one_of_pow_eq_neg_one (by omega) hζ
  rw [pderiv_fermatPoly_eq, map_mul, MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X,
    Fin.cons_succ, affinePseudoOriginVec_last, norm_mul, norm_pow, hnorm, one_pow, mul_one,
    Complex.norm_natCast]

/-- At the pseudo-origin `z₀ = (0, …, 0, ζ)` (`ζ ≠ 0`), the pullback Jacobian `J` is `[I_d | 0]`. -/
theorem hypersurfacePullbackJacobian_affinePseudoOriginVec (d : ℕ) (ζ : ℂ) (hζ : ζ ≠ 0) :
    hypersurfacePullbackJacobian
        (fun k : Fin (d + 1) ↦ MvPolynomial.eval (Fin.cons 1 (affinePseudoOriginVec d ζ))
          (MvPolynomial.pderiv k.succ (fermatPoly (d + 1)))) =
      Matrix.of fun i k ↦ Fin.lastCases 0 (fun j ↦ if i = j then 1 else 0) k := by
  ext i k
  rw [Matrix.of_apply]
  refine Fin.lastCases ?_ (fun j ↦ ?_) k
  · rw [hypersurfacePullbackJacobian_apply_last, Fin.lastCases_last]
    have hgrad_ne : MvPolynomial.eval (Fin.cons 1 (affinePseudoOriginVec d ζ))
        (MvPolynomial.pderiv (Fin.last d).succ (fermatPoly (d + 1))) ≠ 0 := by
      simp only [pderiv_fermatPoly_eq, map_mul, MvPolynomial.eval_C, map_pow,
        MvPolynomial.eval_X, Fin.cons_succ, affinePseudoOriginVec_last]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ hζ)
    simp only [pderiv_fermatPoly_eq, map_mul, MvPolynomial.eval_C, map_pow,
      MvPolynomial.eval_X, Fin.cons_succ, affinePseudoOriginVec_castSucc,
      zero_pow (Nat.succ_ne_zero d), mul_zero, neg_zero, zero_div]
  · rw [hypersurfacePullbackJacobian_apply_castSucc, Fin.lastCases_castSucc]

private lemma pseudoOrigin_pullback_block {d : ℕ} {grad : Fin (d + 1) → ℂ}
    (hJ : hypersurfacePullbackJacobian grad =
      Matrix.of fun i k ↦ Fin.lastCases 0 (fun j ↦ if i = j then 1 else 0) k)
    {M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} {c : ℂ}
    (hM : ∀ i j : Fin d, M (Fin.castSucc i) (Fin.castSucc j) = if i = j then c else 0) :
    hypersurfacePullbackJacobian grad * M * (hypersurfacePullbackJacobian grad)ᴴ =
      c • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  ext i j
  rw [hJ, Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Fin.lastCases_last, star_zero, mul_zero,
    add_zero]
  rw [Finset.sum_eq_single j]
  · simp only [Fin.lastCases_castSucc, ↓reduceIte, star_one, mul_one, Matrix.mul_apply,
      Fin.sum_univ_castSucc]
    rw [Finset.sum_eq_single i]
    · simp only [Matrix.of_apply, Fin.lastCases_castSucc, ↓reduceIte, one_mul, hM i j,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hij : i = j <;> simp [hij]
    · intro k _ hki
      simp [Matrix.of_apply, Fin.lastCases_castSucc, Ne.symm hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro k _ hkj
    simp [Fin.lastCases_castSucc, hkj.symm]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- At the pseudo-origin `z₀ = (0, …, 0, ζ)` (`1 ≤ d`, `ζ^{d + 2} = -1`), the pulled-back
`π`-normalized Fubini–Study metric matrix equals `(1 / (2π)) • 1`. -/
theorem pullback_normalizedFubiniStudyMatrix_affinePseudoOriginVec {d : ℕ} (hd : 1 ≤ d) {ζ : ℂ}
    (hζ : ζ ^ (d + 2) = -1) :
    let grad := fun k : Fin (d + 1) ↦
      MvPolynomial.eval (Fin.cons 1 (affinePseudoOriginVec d ζ))
        (MvPolynomial.pderiv k.succ (fermatPoly (d + 1)))
    hypersurfacePullbackJacobian grad * normalizedFubiniStudyMatrix (affinePseudoOriginVec d ζ) *
      (hypersurfacePullbackJacobian grad)ᴴ =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  intro grad
  have hnorm : ‖ζ‖ = 1 := norm_eq_one_of_pow_eq_neg_one (by omega) hζ
  have hr2 : TauCeti.fsR2 (affinePseudoOriginVec d ζ) = 2 := by
    rw [TauCeti.fsR2_def, Fin.sum_univ_castSucc]
    simp [affinePseudoOriginVec_castSucc, affinePseudoOriginVec_last, hnorm]
    norm_num
  have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; exact one_ne_zero)
  refine pseudoOrigin_pullback_block (hypersurfacePullbackJacobian_affinePseudoOriginVec d ζ hζ_ne)
    fun i j ↦ ?_
  simp only [normalizedFubiniStudyMatrix_apply, rawFubiniStudyMatrix_apply, hr2,
    affinePseudoOriginVec_castSucc, star_zero, mul_zero, sub_zero]
  by_cases hij : i = j <;> simp [hij]

/-- At a pseudo-origin `z₀ = (0, …, 0, ζ)` (`1 ≤ d`, `ζ^{d + 2} = -1`), any positive-definite
Hermitian metric `g_fl` invariant under the pseudo-origin toric and permutation stabilizer and
satisfying the Monge–Ampère equation `det g_fl = κ / ‖∂Q_{d + 1}/∂Z_{d + 1}(1, z₀)‖²` equals
`λ • 1` with `λ = (κ / (n + 1)²)^{1 / d}` (`n = d + 1`). -/
theorem pseudo_origin_flat_metric {d : ℕ} (hd : 1 ≤ d) {κ : ℝ} {ζ : ℂ}
    (hζ : ζ ^ (d + 2) = -1) (g_fl : Matrix (Fin d) (Fin d) ℂ) (hg_pos : g_fl.PosDef)
    (hg_toric : ∀ a : Fin d → ℤ,
      toricStabilizerDiag a * g_fl * (toricStabilizerDiag a)ᴴ = g_fl)
    (hg_perm : ∀ σ : Equiv.Perm (Fin d),
      permStabilizerMat σ * g_fl * (permStabilizerMat σ)ᴴ = g_fl)
    (hg_ma : g_fl.det.re =
      κ / ‖MvPolynomial.eval (Fin.cons 1 (affinePseudoOriginVec d ζ))
        (MvPolynomial.pderiv (Fin.last d).succ (fermatPoly (d + 1)))‖ ^ 2) :
    g_fl = (((κ / ((d + 1 + 1 : ℕ) : ℝ) ^ 2) ^ (1 / (d : ℝ)) : ℝ) : ℂ) •
      (1 : Matrix (Fin d) (Fin d) ℂ) := by
  rw [pderiv_last_affinePseudoOriginVec_norm_sq hζ] at hg_ma
  exact pseudo_origin_metric_eq_scalar_one hd g_fl hg_pos hg_toric hg_perm hg_ma

end PseudoOriginMetric

/-! ### Part 3: Zero-Parameter `s₂` Fit on Pseudo-Origins -/

section ZeroParamFit

/-- Affine symmetric power sum `s_k(z) = (1 + ∑_i |z_i|^{2k}) / (1 + ∑_i |z_i|²)^k` on the
chart `Z₀ = 1`. -/
@[expose] def affineSymmPowerSum (k : ℕ) {n : ℕ} (z : Fin n → ℂ) : ℝ :=
  (1 + ∑ i : Fin n, ‖z i‖ ^ (2 * k)) / (1 + ∑ i : Fin n, ‖z i‖ ^ 2) ^ k

/-- The quadratic symmetric polynomial `s₂(z) = (1 + ∑_i |z_i|⁴) / (1 + ∑_i |z_i|²)²` on the
affine chart `Z₀ = 1`. -/
@[expose] def affineS2 {n : ℕ} (z : Fin n → ℂ) : ℝ :=
  affineSymmPowerSum 2 z

theorem affineS2_def {n : ℕ} (z : Fin n → ℂ) :
    affineS2 z = (1 + ∑ i : Fin n, ‖z i‖ ^ 4) / (1 + ∑ i : Fin n, ‖z i‖ ^ 2) ^ 2 := rfl

/-- `affineSymmPowerSum k z` agrees with `projPowerSum n k [1 : z]`. -/
theorem affineSymmPowerSum_eq_projPowerSum (k : ℕ) {n : ℕ} (z : Fin n → ℂ) :
    affineSymmPowerSum k z =
      projPowerSum n k (Projectivization.mk ℂ
        (Fin.cons (α := fun _ ↦ ℂ) 1 z) (finCons_one_ne_zero z)) := by
  rw [projPowerSum_mk, affineSymmPowerSum, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp

/-- Second-order mixed Wirtinger Hessian matrix `(∂_{z_a} ∂_{\bar z_b} F(z))` of a real-valued
function `F : (Fin n → ℂ) → ℝ`. -/
@[expose] def wirtHessian {n : ℕ} (F : (Fin n → ℂ) → ℝ) (z : Fin n → ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun a b ↦
    TauCeti.wirtDelBar (fun w ↦ TauCeti.wirtDel (fun u ↦ (F u : ℂ)) w a) z b

@[simp, grind =]
theorem wirtHessian_apply {n : ℕ} (F : (Fin n → ℂ) → ℝ) (z : Fin n → ℂ) (a b : Fin n) :
    wirtHessian F z a b =
      TauCeti.wirtDelBar (fun w ↦ TauCeti.wirtDel (fun u ↦ (F u : ℂ)) w a) z b := rfl

/-- Scalar homogeneity of `wirtHessian` for `C²` functions `F : (Fin n → ℂ) → ℝ`. -/
theorem wirtHessian_const_mul {n : ℕ} (c : ℝ) {F : (Fin n → ℂ) → ℝ} {z : Fin n → ℂ}
    (hF : ContDiffAt ℝ 2 F z) :
    wirtHessian (fun u ↦ c * F u) z = (c : ℂ) • wirtHessian F z := by
  have hFc : ContDiffAt ℝ 2 (fun u ↦ (F u : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z hF
  have hF_ev : ∀ᶠ w in nhds z, ContDiffAt ℝ 2 (fun u ↦ (F u : ℂ)) w :=
    hFc.eventually (by simp : (2 : ℕ∞ω) ≠ ∞)
  ext a b
  rw [wirtHessian_apply, Matrix.smul_apply, wirtHessian_apply, smul_eq_mul]
  have hev : (fun w ↦ TauCeti.wirtDel (fun u ↦ ((c * F u : ℝ) : ℂ)) w a) =ᶠ[nhds z]
      fun w ↦ (c : ℂ) • TauCeti.wirtDel (fun u ↦ (F u : ℂ)) w a := by
    filter_upwards [hF_ev] with w hw
    have heq_f : (fun u ↦ ((c * F u : ℝ) : ℂ)) = fun u ↦ (c : ℂ) • (F u : ℂ) := by
      ext u; simp [Complex.ofReal_mul]
    rw [heq_f, TauCeti.wirtDel_const_smul (c : ℂ) (hw.differentiableAt (by simp)) a]
  rw [TauCeti.wirtDelBar_congr_of_eventuallyEq hev b,
    TauCeti.wirtDelBar_const_smul (c : ℂ)
      ((TauCeti.contDiffAt_wirtDel (k := 1) hFc a).differentiableAt (by simp)) b,
    smul_eq_mul]

private lemma contDiff_norm_sq_coord {n : ℕ} (i : Fin n) :
    ContDiff ℝ ∞ (fun w : Fin n → ℂ ↦ ‖w i‖ ^ 2) := by
  have heq : (fun w : Fin n → ℂ ↦ ‖w i‖ ^ 2) =
      fun w ↦ (Complex.reCLM (w i)) ^ 2 + (Complex.imCLM (w i)) ^ 2 := by
    ext w
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.reCLM_apply, Complex.imCLM_apply]
    ring
  rw [heq]
  have hp : ContDiff ℝ ∞ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) i) :=
    ContinuousLinearMap.contDiff _
  exact ((Complex.reCLM.contDiff.comp hp).pow 2).add ((Complex.imCLM.contDiff.comp hp).pow 2)

private lemma hasFDerivAt_norm_sq_coord {n : ℕ} (z : Fin n → ℂ) (i : Fin n) :
    HasFDerivAt (fun w : Fin n → ℂ ↦ ‖w i‖ ^ 2)
      ((2 * (z i).re) • (Complex.reCLM.comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) i)) +
        (2 * (z i).im) • (Complex.imCLM.comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) i))) z := by
  have heq : (fun w : Fin n → ℂ ↦ ‖w i‖ ^ 2) =
      fun w ↦ (Complex.reCLM (w i)) ^ 2 + (Complex.imCLM (w i)) ^ 2 := by
    ext w
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.reCLM_apply, Complex.imCLM_apply]
    ring
  rw [heq]
  let p_i := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) i
  have hre : HasFDerivAt (fun w : Fin n → ℂ ↦ Complex.reCLM (w i)) (Complex.reCLM.comp p_i) z :=
    Complex.reCLM.hasFDerivAt.comp z p_i.hasFDerivAt
  have him : HasFDerivAt (fun w : Fin n → ℂ ↦ Complex.imCLM (w i)) (Complex.imCLM.comp p_i) z :=
    Complex.imCLM.hasFDerivAt.comp z p_i.hasFDerivAt
  convert (hre.pow 2).add (him.pow 2) using 1
  ext v
  dsimp only [p_i]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
  ring

private lemma wirtDel_norm_sq_coord {n : ℕ} (z : Fin n → ℂ) (i a : Fin n) :
    TauCeti.wirtDel (fun w : Fin n → ℂ ↦ ((‖w i‖ ^ 2 : ℝ) : ℂ)) z a =
      if a = i then starRingEnd ℂ (z i) else 0 := by
  rw [TauCeti.wirtDel_def,
    TauCeti.fderiv_ofReal_apply (hasFDerivAt_norm_sq_coord z i).differentiableAt,
    TauCeti.fderiv_ofReal_apply (hasFDerivAt_norm_sq_coord z i).differentiableAt,
    (hasFDerivAt_norm_sq_coord z i).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    TauCeti.stdReVec_apply, TauCeti.stdImVec_apply, smul_eq_mul]
  by_cases hai : a = i
  · subst hai
    simp only [↓reduceIte, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, add_zero, zero_add]
    apply Complex.ext <;> simp [Complex.mul_im]
  · simp [hai, Ne.symm hai]

private lemma wirtDelBar_norm_sq_coord {n : ℕ} (z : Fin n → ℂ) (i b : Fin n) :
    TauCeti.wirtDelBar (fun w : Fin n → ℂ ↦ ((‖w i‖ ^ 2 : ℝ) : ℂ)) z b =
      if b = i then z i else 0 := by
  rw [TauCeti.wirtDelBar_def,
    TauCeti.fderiv_ofReal_apply (hasFDerivAt_norm_sq_coord z i).differentiableAt,
    TauCeti.fderiv_ofReal_apply (hasFDerivAt_norm_sq_coord z i).differentiableAt,
    (hasFDerivAt_norm_sq_coord z i).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    TauCeti.stdReVec_apply, TauCeti.stdImVec_apply, smul_eq_mul]
  by_cases hbi : b = i
  · subst hbi
    simp only [↓reduceIte, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, add_zero, zero_add]
    apply Complex.ext <;> simp [Complex.mul_im]
  · simp [hbi, Ne.symm hbi]

private lemma wirtHessian_norm_sq_coord {n : ℕ} (z : Fin n → ℂ) (i a b : Fin n) :
    TauCeti.wirtDelBar
        (fun w : Fin n → ℂ ↦ TauCeti.wirtDel (fun u ↦ ((‖u i‖ ^ 2 : ℝ) : ℂ)) w a) z b =
      if a = i ∧ b = i then 1 else 0 := by
  have hev : (fun w : Fin n → ℂ ↦ TauCeti.wirtDel (fun u ↦ ((‖u i‖ ^ 2 : ℝ) : ℂ)) w a) =
      fun w ↦ if a = i then starRingEnd ℂ (w i) else 0 :=
    funext fun w ↦ wirtDel_norm_sq_coord w i a
  rw [hev]
  by_cases hai : a = i
  · subst hai
    simp only [↓reduceIte]
    have hd : HasFDerivAt (fun w : Fin n → ℂ ↦ starRingEnd ℂ (w a))
        ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) a)) z :=
      Complex.conjCLE.hasFDerivAt.comp z
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) a).hasFDerivAt
    rw [TauCeti.wirtDelBar_def, hd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      Complex.conjCLE_apply, ContinuousLinearMap.proj_apply,
      TauCeti.stdReVec_apply, TauCeti.stdImVec_apply]
    by_cases hba : b = a
    · subst hba
      simp only [↓reduceIte, map_one, Complex.conj_I, smul_eq_mul]
      ring_nf; norm_num [Complex.I_sq]
    · simp [hba, Ne.symm hba]
  · simp [hai]

private lemma contDiff_affineS2 {n : ℕ} : ContDiff ℝ ∞ (@affineS2 n) := by
  have h1 : ContDiff ℝ ∞ (fun w : Fin n → ℂ ↦ (1 : ℝ) + ∑ i : Fin n, (‖w i‖ ^ 2) ^ 2) :=
    contDiff_const.add (ContDiff.sum fun i _ ↦ (contDiff_norm_sq_coord i).pow 2)
  have h2 : ContDiff ℝ ∞ (fun w : Fin n → ℂ ↦ (1 + ∑ i : Fin n, ‖w i‖ ^ 2) ^ 2) :=
    (contDiff_const.add (ContDiff.sum fun i _ ↦ contDiff_norm_sq_coord i)).pow 2
  have hne : ∀ w : Fin n → ℂ, (1 + ∑ i : Fin n, ‖w i‖ ^ 2) ^ 2 ≠ 0 := fun w ↦
    pow_ne_zero 2 (TauCeti.fsR2_pos w).ne'
  have heq : (@affineS2 n) =
      fun w ↦ ((1 : ℝ) + ∑ i : Fin n, (‖w i‖ ^ 2) ^ 2) / (1 + ∑ i : Fin n, ‖w i‖ ^ 2) ^ 2 := by
    ext w; rw [affineS2_def]; congr 2; refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [heq]
  exact h1.div h2 hne

private lemma affineS2_pos {n : ℕ} (z : Fin n → ℂ) : 0 < affineS2 z := by
  rw [affineS2_def]
  have hnum : 0 < 1 + ∑ i : Fin n, ‖z i‖ ^ 4 := by
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ pow_nonneg (norm_nonneg (z i)) 4]
  have hden : 0 < (1 + ∑ i : Fin n, ‖z i‖ ^ 2) ^ 2 := pow_pos (TauCeti.fsR2_pos z) 2
  exact div_pos hnum hden

/-- At the pseudo-origin `z₀ = (0, …, 0, ζ)` with `‖ζ‖ = 1`, `s₂(z₀) = 1 / 2`. -/
theorem affineS2_pseudoOrigin {d : ℕ} {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    affineS2 (affinePseudoOriginVec d ζ) = 1 / 2 := by
  rw [affineS2_def, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [affinePseudoOriginVec_castSucc, affinePseudoOriginVec_last, norm_zero,
    zero_pow (by norm_num : 4 ≠ 0), zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero,
    zero_add, hζ, one_pow]
  norm_num

private noncomputable def s2RealFun (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  (1 + ∑ i : Fin n, x i ^ 2) / (1 + ∑ i : Fin n, x i) ^ 2

private lemma hasDerivAt_s2RealFun_line {n : ℕ} (x v : Fin n → ℝ)
    (hx : 1 + ∑ i : Fin n, x i ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ s2RealFun n (x + t • v))
      ((2 * (∑ i : Fin n, x i * v i) * (1 + ∑ i : Fin n, x i) -
          2 * (1 + ∑ i : Fin n, x i ^ 2) * (∑ i : Fin n, v i)) /
        (1 + ∑ i : Fin n, x i) ^ 3) 0 := by
  let S1 : ℝ := ∑ i : Fin n, x i
  let S2 : ℝ := ∑ i : Fin n, x i ^ 2
  let V1 : ℝ := ∑ i : Fin n, v i
  let XV : ℝ := ∑ i : Fin n, x i * v i
  have hnum : HasDerivAt (fun t : ℝ ↦ 1 + ∑ i : Fin n, (x i + t * v i) ^ 2) (2 * XV) 0 := by
    have hsum : HasDerivAt (fun t : ℝ ↦ ∑ i : Fin n, (x i + t * v i) ^ 2)
        (∑ i : Fin n, ((2 : ℝ) * (x i + id (0 : ℝ) * v i) ^ (2 - 1) * (0 + 1 * v i))) 0 :=
      HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
        ((hasDerivAt_const (0 : ℝ) (x i)).fun_add
          ((hasDerivAt_id (0 : ℝ)).mul_const (v i))).pow 2
    convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add hsum using 1
    simp only [id_eq, zero_add, one_mul, zero_mul, add_zero, Nat.add_one_sub_one, pow_one,
      XV, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hden_lin : HasDerivAt (fun t : ℝ ↦ 1 + ∑ i : Fin n, (x i + t * v i)) V1 0 := by
    have hsum : HasDerivAt (fun t : ℝ ↦ ∑ i : Fin n, (x i + t * v i))
        (∑ i : Fin n, ((0 : ℝ) + 1 * v i)) 0 := by
      convert HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦
        (hasDerivAt_const (0 : ℝ) (x i)).fun_add ((hasDerivAt_id (0 : ℝ)).mul_const (v i)) using 1
      ext t; simp
    convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add hsum using 1
    simp [V1]
  have hden : HasDerivAt (fun t : ℝ ↦ (1 + ∑ i : Fin n, (x i + t * v i)) ^ 2)
      (2 * (1 + S1) * V1) 0 := by
    convert hden_lin.pow 2 using 1
    simp [S1, mul_assoc]
  have hden0 : (1 + ∑ i : Fin n, (x i + (0 : ℝ) * v i)) ^ 2 ≠ 0 := by
    simpa [S1] using pow_ne_zero 2 hx
  have hquot := hnum.div hden hden0
  have heq_fun : (fun t : ℝ ↦ s2RealFun n (x + t • v)) =
      fun t ↦ (1 + ∑ i : Fin n, (x i + t * v i) ^ 2) / (1 + ∑ i : Fin n, (x i + t * v i)) ^ 2 := by
    ext t; simp [s2RealFun]
  rw [heq_fun]
  convert hquot using 1
  have h1 : (1 + ∑ i : Fin n, (x i + (0 : ℝ) * v i)) = 1 + S1 := by simp [S1]
  have h2 : (1 + ∑ i : Fin n, (x i + (0 : ℝ) * v i) ^ 2) = 1 + S2 := by simp [S2]
  rw [h1, h2]
  have hx' : 1 + S1 ≠ 0 := hx
  field_simp [hx']
  ring

private lemma isOpen_s2RealDomain (n : ℕ) :
    IsOpen {x : Fin n → ℝ | 0 < 1 + ∑ i : Fin n, x i} :=
  isOpen_lt continuous_const
    (contDiff_const (n := ∞) |>.add
      (ContDiff.sum fun i _ ↦ contDiff_apply ℝ (fun _ ↦ ℝ) i)).continuous

private lemma contDiffOn_s2RealFun (n : ℕ) (k : ℕ∞ω) :
    ContDiffOn ℝ k (s2RealFun n) {x : Fin n → ℝ | 0 < 1 + ∑ i : Fin n, x i} := by
  refine ContDiffOn.div ?_ ?_ (fun x hx ↦ pow_ne_zero 2 hx.ne')
  · exact (contDiff_const.add
      (ContDiff.sum fun i _ ↦ (contDiff_apply ℝ (fun _ ↦ ℝ) i).pow 2)).contDiffOn
  · exact ((contDiff_const.add
      (ContDiff.sum fun i _ ↦ contDiff_apply ℝ (fun _ ↦ ℝ) i)).pow 2).contDiffOn

private lemma realPartDeriv_s2RealFun_pseudoOrigin {d : ℕ} (k : Fin (d + 1)) :
    realPartDeriv (s2RealFun (d + 1)) (Pi.single (Fin.last d) (1 : ℝ)) k =
      Fin.lastCases 0 (fun _ ↦ -(1 / 2 : ℝ)) k := by
  let x₀ : Fin (d + 1) → ℝ := Pi.single (Fin.last d) 1
  have hx₀_sum : 1 + ∑ i : Fin (d + 1), x₀ i = 2 := by
    rw [Fin.sum_univ_castSucc]
    simp [x₀]
    norm_num
  have hx₀_sq : 1 + ∑ i : Fin (d + 1), x₀ i ^ 2 = 2 := by
    rw [Fin.sum_univ_castSucc]
    simp [x₀]
    norm_num
  have hx₀_mem : x₀ ∈ {x : Fin (d + 1) → ℝ | 0 < 1 + ∑ i : Fin (d + 1), x i} := by
    dsimp only [Set.mem_ofPred_eq]
    linarith
  have hcd : ContDiffAt ℝ 1 (s2RealFun (d + 1)) x₀ :=
    (contDiffOn_s2RealFun (d + 1) 1).contDiffAt ((isOpen_s2RealDomain (d + 1)).mem_nhds hx₀_mem)
  have hline : HasDerivAt (fun t : ℝ ↦ x₀ + t • Pi.single k (1 : ℝ)) (Pi.single k 1) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) x₀).fun_add
      ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single k (1 : ℝ)))
  have hd_line : HasDerivAt (fun t : ℝ ↦ s2RealFun (d + 1) (x₀ + t • Pi.single k 1))
      (realPartDeriv (s2RealFun (d + 1)) x₀ k) 0 := by
    rw [realPartDeriv_def]
    have hfd := (hcd.differentiableAt (by simp)).hasFDerivAt
    have hx₀_eq : x₀ = x₀ + (0 : ℝ) • Pi.single k (1 : ℝ) := by simp
    rw [hx₀_eq] at hfd
    have hcomp := hfd.comp_hasDerivAt 0 hline
    rw [← hx₀_eq] at hcomp
    exact hcomp
  have hd_explicit := hasDerivAt_s2RealFun_line x₀ (Pi.single k (1 : ℝ))
    (by rw [hx₀_sum]; norm_num)
  have heq := hd_line.unique hd_explicit
  rw [heq, hx₀_sum, hx₀_sq]
  have hxv : ∑ i : Fin (d + 1), x₀ i * Pi.single (M := fun _ ↦ ℝ) k 1 i = x₀ k := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik; simp [Pi.single_eq_of_ne hik]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hv1 : ∑ i : Fin (d + 1), Pi.single (M := fun _ ↦ ℝ) k 1 i = 1 := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik; simp [Pi.single_eq_of_ne hik]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [hxv, hv1]
  refine Fin.lastCases ?_ (fun j ↦ ?_) k
  · simp [x₀]
  · simp [x₀]
    norm_num

/-- All first-order Wirtinger derivatives of `affineS2` vanish at the pseudo-origin
`z₀ = (0, …, 0, ζ)` (`‖ζ‖ = 1`). -/
theorem wirtDel_affineS2_pseudoOrigin {d : ℕ} {ζ : ℂ} (hζ : ‖ζ‖ = 1) (a : Fin (d + 1)) :
    TauCeti.wirtDel (fun u ↦ (affineS2 u : ℂ)) (affinePseudoOriginVec d ζ) a = 0 := by
  have heq : (fun u ↦ (affineS2 u : ℂ)) =
      fun u ↦ (s2RealFun (d + 1) (fun k ↦ ‖u k‖ ^ 2) : ℂ) := by
    ext u
    simp only [affineS2_def, s2RealFun, Complex.ofReal_inj]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hfz : (fun k ↦ ‖affinePseudoOriginVec d ζ k‖ ^ 2) = Pi.single (Fin.last d) 1 := by
    ext k; refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · simp [hζ]
    · simp
  have hg_diff :
      DifferentiableAt ℝ (s2RealFun (d + 1)) (fun k ↦ ‖affinePseudoOriginVec d ζ k‖ ^ 2) := by
    refine ((contDiffOn_s2RealFun (d + 1) 1).contDiffAt
      ((isOpen_s2RealDomain (d + 1)).mem_nhds ?_)).differentiableAt (by simp)
    rw [hfz, Set.mem_ofPred_eq, Fin.sum_univ_castSucc]
    simp
  rw [heq,
    wirtDel_comp_ofReal (fun i ↦ (hasFDerivAt_norm_sq_coord _ i).differentiableAt) hg_diff a,
    hfz]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [realPartDeriv_s2RealFun_pseudoOrigin k, wirtDel_norm_sq_coord]
  refine Fin.lastCases ?_ (fun j ↦ ?_) k
  · simp
  · by_cases haj : a = Fin.castSucc j
    · subst haj; simp
    · simp [haj]

/-- All antiholomorphic first-order Wirtinger derivatives of `affineS2` vanish at the
pseudo-origin `z₀ = (0, …, 0, ζ)` (`‖ζ‖ = 1`). -/
theorem wirtDelBar_affineS2_pseudoOrigin {d : ℕ} {ζ : ℂ} (hζ : ‖ζ‖ = 1) (b : Fin (d + 1)) :
    TauCeti.wirtDelBar (fun u ↦ (affineS2 u : ℂ)) (affinePseudoOriginVec d ζ) b = 0 := by
  have heq : (fun u ↦ (affineS2 u : ℂ)) =
      fun u ↦ (s2RealFun (d + 1) (fun k ↦ ‖u k‖ ^ 2) : ℂ) := by
    ext u
    simp only [affineS2_def, s2RealFun, Complex.ofReal_inj]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hfz : (fun k ↦ ‖affinePseudoOriginVec d ζ k‖ ^ 2) = Pi.single (Fin.last d) 1 := by
    ext k; refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · simp [hζ]
    · simp
  have hg_diff :
      DifferentiableAt ℝ (s2RealFun (d + 1)) (fun k ↦ ‖affinePseudoOriginVec d ζ k‖ ^ 2) := by
    refine ((contDiffOn_s2RealFun (d + 1) 1).contDiffAt
      ((isOpen_s2RealDomain (d + 1)).mem_nhds ?_)).differentiableAt (by simp)
    rw [hfz, Set.mem_ofPred_eq, Fin.sum_univ_castSucc]
    simp
  rw [heq,
    wirtDelBar_comp_ofReal (fun i ↦ (hasFDerivAt_norm_sq_coord _ i).differentiableAt) hg_diff b,
    hfz]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [realPartDeriv_s2RealFun_pseudoOrigin k, wirtDelBar_norm_sq_coord]
  refine Fin.lastCases ?_ (fun j ↦ ?_) k
  · simp
  · by_cases hbj : b = Fin.castSucc j
    · subst hbj; simp
    · simp [hbj]

/-- On the `d` tangent directions `Fin.castSucc i`, `Fin.castSucc j` at the pseudo-origin
`z₀ = (0, …, 0, ζ)` (`‖ζ‖ = 1`), the Wirtinger Hessian of `affineS2` equals `-(1 / 2) δ_{ij}`. -/
theorem wirtHessian_affineS2_pseudoOrigin {d : ℕ} {ζ : ℂ} (hζ : ‖ζ‖ = 1) (i j : Fin d) :
    wirtHessian affineS2 (affinePseudoOriginVec d ζ) (Fin.castSucc i) (Fin.castSucc j) =
      if i = j then -(1 / 2 : ℂ) else 0 := by
  have heq : (fun u ↦ (affineS2 u : ℂ)) =
      fun u ↦ (s2RealFun (d + 1) (fun k ↦ ‖u k‖ ^ 2) : ℂ) := by
    ext u
    simp only [affineS2_def, s2RealFun, Complex.ofReal_inj]
    congr 2
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hfz : (fun k ↦ ‖affinePseudoOriginVec d ζ k‖ ^ 2) = Pi.single (Fin.last d) 1 := by
    ext k; refine Fin.lastCases ?_ (fun l ↦ ?_) k
    · simp [hζ]
    · simp
  have hf_cd :
      ContDiffAt ℝ 2 (fun u : Fin (d + 1) → ℂ ↦ fun k ↦ ‖u k‖ ^ 2)
        (affinePseudoOriginVec d ζ) :=
    ((contDiff_pi.mpr fun k ↦ contDiff_norm_sq_coord k).of_le (by simp)).contDiffAt
  have hg_cd :
      ContDiffAt ℝ 2 (s2RealFun (d + 1)) (fun k ↦ ‖affinePseudoOriginVec d ζ k‖ ^ 2) := by
    refine (contDiffOn_s2RealFun (d + 1) 2).contDiffAt ((isOpen_s2RealDomain (d + 1)).mem_nhds ?_)
    rw [hfz, Set.mem_ofPred_eq, Fin.sum_univ_castSucc]
    simp
  rw [wirtHessian_apply, heq,
    wirtDelBar_wirtDel_comp_ofReal hf_cd hg_cd (Fin.castSucc i) (Fin.castSucc j)]
  have hdel0 (k : Fin (d + 1)) :
      TauCeti.wirtDel (fun w ↦ ((‖w k‖ ^ 2 : ℝ) : ℂ))
        (affinePseudoOriginVec d ζ) (Fin.castSucc i) = 0 := by
    rw [wirtDel_norm_sq_coord]
    split_ifs with h
    · subst h; simp
    · rfl
  have hsum1 : ∑ k : Fin (d + 1), ∑ l : Fin (d + 1),
      (realPartDeriv (fun y ↦ realPartDeriv (s2RealFun (d + 1)) y k)
        (fun m ↦ ‖affinePseudoOriginVec d ζ m‖ ^ 2) l : ℂ) *
      TauCeti.wirtDel (fun w ↦ ((‖w k‖ ^ 2 : ℝ) : ℂ))
        (affinePseudoOriginVec d ζ) (Fin.castSucc i) *
      TauCeti.wirtDelBar (fun w ↦ ((‖w l‖ ^ 2 : ℝ) : ℂ))
        (affinePseudoOriginVec d ζ) (Fin.castSucc j) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
    rw [hdel0 k]; ring
  rw [hsum1, zero_add, hfz, Fin.sum_univ_castSucc]
  simp only [realPartDeriv_s2RealFun_pseudoOrigin, Fin.lastCases_last, Complex.ofReal_zero,
    zero_mul, add_zero, Fin.lastCases_castSucc]
  rw [Finset.sum_eq_single i]
  · simp only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    rw [wirtHessian_norm_sq_coord]
    simp only [Fin.castSucc_inj, true_and]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  · intro k _ hki
    have h0 : TauCeti.wirtDelBar
        (fun w ↦ TauCeti.wirtDel (fun u ↦ ((‖u (Fin.castSucc k)‖ ^ 2 : ℝ) : ℂ))
          w (Fin.castSucc i))
        (affinePseudoOriginVec d ζ) (Fin.castSucc j) = 0 := by
      rw [wirtHessian_norm_sq_coord]
      simp [Fin.castSucc_inj, Ne.symm hki]
    rw [h0, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Pulling back `wirtHessian affineS2` to the `d`-dimensional hypersurface tangent space at the
pseudo-origin `z₀ = (0, …, 0, ζ)` (`1 ≤ d`, `ζ^{d + 2} = -1`) gives `-(1 / 2) • 1`. -/
theorem pullback_wirtHessian_affineS2_pseudoOrigin {d : ℕ} (hd : 1 ≤ d) {ζ : ℂ}
    (hζ : ζ ^ (d + 2) = -1) :
    let grad := fun k : Fin (d + 1) ↦
      MvPolynomial.eval (Fin.cons 1 (affinePseudoOriginVec d ζ))
        (MvPolynomial.pderiv k.succ (fermatPoly (d + 1)))
    hypersurfacePullbackJacobian grad * wirtHessian affineS2 (affinePseudoOriginVec d ζ) *
      (hypersurfacePullbackJacobian grad)ᴴ =
      (-(1 / 2 : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  intro grad
  have hnorm : ‖ζ‖ = 1 := norm_eq_one_of_pow_eq_neg_one (by omega) hζ
  have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; exact one_ne_zero)
  refine pseudoOrigin_pullback_block (hypersurfacePullbackJacobian_affinePseudoOriginVec d ζ hζ_ne)
    fun i j ↦ wirtHessian_affineS2_pseudoOrigin hnorm i j

private lemma wirtHessian_real_comp_affineS2_pseudoOrigin {d : ℕ} {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    {g : ℝ → ℝ} (hg : ContDiffAt ℝ 2 g (affineS2 (affinePseudoOriginVec d ζ))) (i j : Fin d) :
    wirtHessian (fun u ↦ g (affineS2 u)) (affinePseudoOriginVec d ζ)
        (Fin.castSucc i) (Fin.castSucc j) =
      ((deriv g (affineS2 (affinePseudoOriginVec d ζ)) : ℝ) : ℂ) *
        (if i = j then -(1 / 2 : ℂ) else 0) := by
  let f : (Fin (d + 1) → ℂ) → (Fin 1 → ℝ) := fun u _ ↦ affineS2 u
  let g1 : (Fin 1 → ℝ) → ℝ := fun y ↦ g (y 0)
  have heq : (fun u ↦ (g (affineS2 u) : ℂ)) = fun u ↦ (g1 (f u) : ℂ) := rfl
  have hf_cd : ContDiffAt ℝ 2 f (affinePseudoOriginVec d ζ) :=
    ((contDiff_pi.mpr fun _ ↦ contDiff_affineS2).of_le (by simp)).contDiffAt
  have hg1_cd : ContDiffAt ℝ 2 g1 (f (affinePseudoOriginVec d ζ)) :=
    hg.comp (f (affinePseudoOriginVec d ζ))
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).contDiff.contDiffAt
  rw [wirtHessian_apply, heq,
    wirtDelBar_wirtDel_comp_ofReal hf_cd hg1_cd (Fin.castSucc i) (Fin.castSucc j)]
  have hsum_zero : ∑ k : Fin 1, ∑ l : Fin 1,
      (realPartDeriv (fun y ↦ realPartDeriv g1 y k) (f (affinePseudoOriginVec d ζ)) l : ℂ) *
        TauCeti.wirtDel (fun w ↦ (f w k : ℂ)) (affinePseudoOriginVec d ζ) (Fin.castSucc i) *
        TauCeti.wirtDelBar (fun w ↦ (f w l : ℂ))
          (affinePseudoOriginVec d ζ) (Fin.castSucc j) = 0 := by
    simp only [Fin.sum_univ_one, Fin.isValue]
    change _ * TauCeti.wirtDel (fun w ↦ (affineS2 w : ℂ))
        (affinePseudoOriginVec d ζ) (Fin.castSucc i) * _ = 0
    rw [wirtDel_affineS2_pseudoOrigin hζ (Fin.castSucc i)]
    ring
  rw [hsum_zero, zero_add]
  simp only [Fin.sum_univ_one, Fin.isValue]
  have hd_g1 : realPartDeriv g1 (f (affinePseudoOriginVec d ζ)) 0 =
      deriv g (affineS2 (affinePseudoOriginVec d ζ)) := by
    have hcomp := (hg.differentiableAt (by simp)).hasDerivAt.hasFDerivAt.comp
      (f (affinePseudoOriginVec d ζ))
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt
    have hfd := hcomp.fderiv
    have hg1_eq : g1 = g ∘ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) := rfl
    rw [realPartDeriv_def, hg1_eq, hfd]
    simp
  rw [hd_g1]
  change _ * TauCeti.wirtDelBar
      (fun w ↦ TauCeti.wirtDel (fun u ↦ (affineS2 u : ℂ)) w (Fin.castSucc i))
      (affinePseudoOriginVec d ζ) (Fin.castSucc j) = _
  rw [← wirtHessian_apply, wirtHessian_affineS2_pseudoOrigin hζ i j]

/-- For `0 < α`, the potential `φ = √(α s₂)` yields the pulled-back Kähler metric
`(1 / (2π) - √(2α) / 4) • 1` at the pseudo-origin `z₀ = (0, …, 0, ζ)` (`1 ≤ d`, `ζ^{d + 2} = -1`).
-/
theorem pullback_sqrt_alpha_s2_metric {d : ℕ} (hd : 1 ≤ d) {ζ : ℂ} (hζ : ζ ^ (d + 2) = -1)
    {α : ℝ} (hα : 0 < α) :
    let grad := fun k : Fin (d + 1) ↦
      MvPolynomial.eval (Fin.cons 1 (affinePseudoOriginVec d ζ))
        (MvPolynomial.pderiv k.succ (fermatPoly (d + 1)))
    let J := hypersurfacePullbackJacobian grad
    J * (normalizedFubiniStudyMatrix (affinePseudoOriginVec d ζ) +
        wirtHessian (fun u ↦ Real.sqrt (α * affineS2 u)) (affinePseudoOriginVec d ζ)) * Jᴴ =
      ((1 / (2 * Real.pi) - Real.sqrt (2 * α) / 4 : ℝ) : ℂ) •
        (1 : Matrix (Fin d) (Fin d) ℂ) := by
  intro grad J
  have hnorm : ‖ζ‖ = 1 := norm_eq_one_of_pow_eq_neg_one (by omega) hζ
  let g : ℝ → ℝ := fun s ↦ Real.sqrt (α * s)
  have hs0 : affineS2 (affinePseudoOriginVec d ζ) = 1 / 2 := affineS2_pseudoOrigin hnorm
  have hαs_ne : α * affineS2 (affinePseudoOriginVec d ζ) ≠ 0 := by rw [hs0]; positivity
  have hg_cd : ContDiffAt ℝ 2 g (affineS2 (affinePseudoOriginVec d ζ)) :=
    (Real.contDiffAt_sqrt hαs_ne).comp _ (contDiff_const.mul contDiff_id).contDiffAt
  have hg_deriv : deriv g (affineS2 (affinePseudoOriginVec d ζ)) = Real.sqrt (2 * α) / 2 := by
    have hmul_deriv : HasDerivAt (fun s : ℝ ↦ α * s) α (1 / 2 : ℝ) := by
      simpa using (hasDerivAt_id (1 / 2 : ℝ)).const_mul α
    have hd_g : HasDerivAt g (1 / (2 * Real.sqrt (α * (1 / 2))) * α)
        (affineS2 (affinePseudoOriginVec d ζ)) := by
      rw [hs0]
      exact (Real.hasDerivAt_sqrt (by positivity)).comp (1 / 2) hmul_deriv
    rw [hd_g.deriv]
    have hsq : Real.sqrt (α * (1 / 2)) = Real.sqrt α / Real.sqrt 2 := by
      rw [← div_eq_mul_one_div, Real.sqrt_div hα.le]
    have h2 : Real.sqrt (2 * α) = Real.sqrt 2 * Real.sqrt α := Real.sqrt_mul (by norm_num) α
    have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsqa_ne : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
    have hsq_a : Real.sqrt α * Real.sqrt α = α := Real.mul_self_sqrt hα.le
    rw [hsq, h2]
    calc (1 / (2 * (Real.sqrt α / Real.sqrt 2))) * α
        = (Real.sqrt 2 * (Real.sqrt α * Real.sqrt α)) / (2 * Real.sqrt α) := by
            rw [hsq_a]; field_simp [hsq2_ne]
      _ = (Real.sqrt 2 * Real.sqrt α) / 2 := by
            field_simp [hsqa_ne]
  have hw_pull : J * wirtHessian (fun u ↦ g (affineS2 u)) (affinePseudoOriginVec d ζ) * Jᴴ =
      (-(Real.sqrt (2 * α) / 4 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; exact one_ne_zero)
    refine pseudoOrigin_pullback_block
      (hypersurfacePullbackJacobian_affinePseudoOriginVec d ζ hζ_ne) fun i j ↦ ?_
    rw [wirtHessian_real_comp_affineS2_pseudoOrigin hnorm hg_cd i j, hg_deriv]
    by_cases hij : i = j
    · subst hij; simp; ring
    · simp [hij]
  have hfs_pull :
      J * normalizedFubiniStudyMatrix (affinePseudoOriginVec d ζ) * Jᴴ =
        ((1 / (2 * Real.pi) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    simpa [grad, J] using pullback_normalizedFubiniStudyMatrix_affinePseudoOriginVec hd hζ
  rw [Matrix.mul_add, Matrix.add_mul, hfs_pull]
  change ((1 / (2 * Real.pi) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) +
      J * wirtHessian (fun u ↦ g (affineS2 u)) (affinePseudoOriginVec d ζ) * Jᴴ = _
  rw [hw_pull, ← add_smul]
  congr 1
  push_cast
  ring

/-- For any real coefficient `c : ℝ`, the potential `φ = c √s₂` yields the pulled-back Kähler
metric `(1 / (2π) - (√2 / 4) c) • 1` at the pseudo-origin `z₀ = (0, …, 0, ζ)`. -/
theorem pullback_const_sqrt_s2_metric {d : ℕ} (hd : 1 ≤ d) {ζ : ℂ} (hζ : ζ ^ (d + 2) = -1)
    (c : ℝ) :
    let grad := fun k : Fin (d + 1) ↦
      MvPolynomial.eval (Fin.cons 1 (affinePseudoOriginVec d ζ))
        (MvPolynomial.pderiv k.succ (fermatPoly (d + 1)))
    let J := hypersurfacePullbackJacobian grad
    J * (normalizedFubiniStudyMatrix (affinePseudoOriginVec d ζ) +
        wirtHessian (fun u ↦ c * Real.sqrt (affineS2 u)) (affinePseudoOriginVec d ζ)) * Jᴴ =
      ((1 / (2 * Real.pi) - (Real.sqrt 2 / 4) * c : ℝ) : ℂ) •
        (1 : Matrix (Fin d) (Fin d) ℂ) := by
  intro grad J
  have hnorm : ‖ζ‖ = 1 := norm_eq_one_of_pow_eq_neg_one (by omega) hζ
  let g : ℝ → ℝ := fun s ↦ c * Real.sqrt s
  have hs0 : affineS2 (affinePseudoOriginVec d ζ) = 1 / 2 := affineS2_pseudoOrigin hnorm
  have hg_cd : ContDiffAt ℝ 2 g (affineS2 (affinePseudoOriginVec d ζ)) :=
    contDiffAt_const.mul (Real.contDiffAt_sqrt (by rw [hs0]; norm_num))
  have hg_deriv : deriv g (affineS2 (affinePseudoOriginVec d ζ)) = c * (Real.sqrt 2 / 2) := by
    have hd_g : HasDerivAt g (c * (1 / (2 * Real.sqrt (1 / 2))))
        (affineS2 (affinePseudoOriginVec d ζ)) := by
      rw [hs0]
      exact (Real.hasDerivAt_sqrt (by norm_num)).const_mul c
    rw [hd_g.deriv]
    have hsq : Real.sqrt (1 / 2 : ℝ) = 1 / Real.sqrt 2 := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    rw [hsq]
    field_simp [hsq2_ne]
  have hw_pull : J * wirtHessian (fun u ↦ g (affineS2 u)) (affinePseudoOriginVec d ζ) * Jᴴ =
      (-((Real.sqrt 2 / 4) * c : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; exact one_ne_zero)
    refine pseudoOrigin_pullback_block
      (hypersurfacePullbackJacobian_affinePseudoOriginVec d ζ hζ_ne) fun i j ↦ ?_
    rw [wirtHessian_real_comp_affineS2_pseudoOrigin hnorm hg_cd i j, hg_deriv]
    by_cases hij : i = j
    · subst hij; simp; ring
    · simp [hij]
  have hfs_pull :
      J * normalizedFubiniStudyMatrix (affinePseudoOriginVec d ζ) * Jᴴ =
        ((1 / (2 * Real.pi) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    simpa [grad, J] using pullback_normalizedFubiniStudyMatrix_affinePseudoOriginVec hd hζ
  rw [Matrix.mul_add, Matrix.add_mul, hfs_pull]
  change ((1 / (2 * Real.pi) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) +
      J * wirtHessian (fun u ↦ g (affineS2 u)) (affinePseudoOriginVec d ζ) * Jᴴ = _
  rw [hw_pull, ← add_smul]
  congr 1
  push_cast
  ring

/-- Exact coefficient matching condition for `φ = c √s₂` on a pseudo-origin:
`1 / (2π) - (√2 / 4) c = λ ↔ c = √2 (1 / π - 2λ)`, yielding `φ = (1 / π - 2λ) √(2 s₂)`. -/
theorem zero_param_fit_coeff_iff (lam c : ℝ) :
    1 / (2 * Real.pi) - (Real.sqrt 2 / 4) * c = lam ↔
      c = Real.sqrt 2 * (1 / Real.pi - 2 * lam) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  constructor
  · intro h
    have hc : Real.sqrt 2 * c = 4 * (1 / (2 * Real.pi) - lam) := by linarith
    calc c = (Real.sqrt 2 * (Real.sqrt 2 * c)) / 2 := by
            rw [← mul_assoc, Real.mul_self_sqrt (by norm_num)]; ring
      _ = (Real.sqrt 2 * (4 * (1 / (2 * Real.pi) - lam))) / 2 := by rw [hc]
      _ = Real.sqrt 2 * (1 / Real.pi - 2 * lam) := by field_simp [hpi]; ring
  · rintro rfl
    calc 1 / (2 * Real.pi) - (Real.sqrt 2 / 4) * (Real.sqrt 2 * (1 / Real.pi - 2 * lam))
        = 1 / (2 * Real.pi) - (Real.sqrt 2 * Real.sqrt 2) / 4 * (1 / Real.pi - 2 * lam) := by ring
      _ = 1 / (2 * Real.pi) - 2 / 4 * (1 / Real.pi - 2 * lam) := by
            rw [Real.mul_self_sqrt (by norm_num)]
      _ = lam := by field_simp [hpi]; ring

private lemma zero_param_fit_alpha_alg {lam α : ℝ} (hlam : lam < 1 / (2 * Real.pi)) (hα : 0 < α) :
    1 / (2 * Real.pi) - Real.sqrt (2 * α) / 4 = lam ↔
      α = 2 * (1 / Real.pi - 2 * lam) ^ 2 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h2a : Real.sqrt (2 * α) / 4 = (Real.sqrt 2 / 4) * Real.sqrt α := by
    rw [Real.sqrt_mul (by norm_num) α]; ring
  rw [h2a, zero_param_fit_coeff_iff]
  have hsub_pos : 0 < 1 / Real.pi - 2 * lam := by
    have h1 : 1 / Real.pi = 2 * (1 / (2 * Real.pi)) := by field_simp [hpi]
    linarith
  constructor
  · intro h
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) h
    change Real.sqrt α ^ 2 = (Real.sqrt 2 * (1 / Real.pi - 2 * lam)) ^ 2 at hsq
    rw [Real.sq_sqrt hα.le, mul_pow, Real.sq_sqrt (by norm_num)] at hsq
    exact hsq
  · rintro rfl
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hsub_pos.le]

private lemma posDef_ofReal_smul_one_iff {d : ℕ} (hd : 1 ≤ d) (μ : ℝ) :
    (((μ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosDef) ↔ 0 < μ := by
  constructor
  · intro hpos
    let i0 : Fin d := ⟨0, by omega⟩
    let v : Fin d → ℂ := Pi.single i0 1
    have hv : v ≠ 0 := fun h ↦ by have := congrFun h i0; simp [v] at this
    have hq := hpos.dotProduct_mulVec_pos hv
    have hquad : star v ⬝ᵥ (((μ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ v) = (μ : ℂ) := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, dotProduct,
        Finset.sum_eq_single i0]
      · simp [v]
      · intro b _ hb; simp [v, Pi.single_eq_of_ne hb]
      · intro hi; exact absurd (Finset.mem_univ i0) hi
    rw [hquad, RCLike.pos_iff] at hq
    exact hq.1
  · intro hμ
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
    · ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        RCLike.star_def]
      by_cases hij : j = i
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    · obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hv
      have hsum_pos : 0 < ∑ i : Fin d, ‖v i‖ ^ 2 :=
        Finset.sum_pos' (fun i _ ↦ sq_nonneg _)
          ⟨i0, Finset.mem_univ i0, sq_pos_of_pos (norm_pos_iff.mpr hi0)⟩
      have hquad :
          star v ⬝ᵥ (((μ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ v) =
            ((μ * ∑ i : Fin d, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
          Pi.star_apply, RCLike.star_def]
        have hterm (i : Fin d) : starRingEnd ℂ (v i) * ((μ : ℂ) * v i) =
            ((μ * ‖v i‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_left_comm, Complex.conj_mul', Complex.ofReal_mul, Complex.ofReal_pow]
        simp_rw [hterm, ← Complex.ofReal_sum, ← Finset.mul_sum]
      rw [hquad, RCLike.pos_iff]
      simp only [RCLike.re_to_complex, RCLike.im_to_complex, Complex.ofReal_re, Complex.ofReal_im,
        and_true]
      exact mul_pos hμ hsum_pos

/-- End-to-end pseudo-origin matching for `φ = √(α s₂)` (`1 ≤ d`, `ζ^{d + 2} = -1`, `0 < α`):
the pulled-back Kähler metric `g = J (g_FS^{(π)} + ∂∂̄ √(α s₂)) Jᴴ` equals `λ I_d` and is positive
definite if and only if `0 < λ < 1 / (2π)` and `α = 2 (1 / π - 2λ)²`. -/
theorem zero_param_fit_alpha_iff {d : ℕ} (hd : 1 ≤ d) {ζ : ℂ} (hζ : ζ ^ (d + 2) = -1)
    (lam : ℝ) {α : ℝ} (hα : 0 < α) :
    let grad := fun k : Fin (d + 1) ↦
      MvPolynomial.eval (Fin.cons 1 (affinePseudoOriginVec d ζ))
        (MvPolynomial.pderiv k.succ (fermatPoly (d + 1)))
    let J := hypersurfacePullbackJacobian grad
    let g := J * (normalizedFubiniStudyMatrix (affinePseudoOriginVec d ζ) +
        wirtHessian (fun u ↦ Real.sqrt (α * affineS2 u)) (affinePseudoOriginVec d ζ)) * Jᴴ
    (g = (lam : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) ∧ g.PosDef) ↔
      0 < lam ∧ lam < 1 / (2 * Real.pi) ∧ α = 2 * (1 / Real.pi - 2 * lam) ^ 2 := by
  intro grad J g
  have hg := pullback_sqrt_alpha_s2_metric hd hζ hα
  change g = _ at hg
  let i0 : Fin d := ⟨0, by omega⟩
  constructor
  · rintro ⟨hlam, hpos⟩
    have hcoeff : 1 / (2 * Real.pi) - Real.sqrt (2 * α) / 4 = lam := by
      have h00 := congrArg Complex.re (congrFun (congrFun (hg.symm.trans hlam) i0) i0)
      simpa [i0] using h00
    have hlam_pos : 0 < lam := by
      rw [hlam, posDef_ofReal_smul_one_iff hd] at hpos
      exact hpos
    have hsq_pos : 0 < Real.sqrt (2 * α) / 4 := div_pos (Real.sqrt_pos.mpr (by positivity))
      (by norm_num)
    have hlam_lt : lam < 1 / (2 * Real.pi) := by linarith
    exact ⟨hlam_pos, hlam_lt, (zero_param_fit_alpha_alg hlam_lt hα).mp hcoeff⟩
  · rintro ⟨hlam_pos, hlam_lt, hα_eq⟩
    have hcoeff : 1 / (2 * Real.pi) - Real.sqrt (2 * α) / 4 = lam :=
      (zero_param_fit_alpha_alg hlam_lt hα).mpr hα_eq
    have hg_lam : g = (lam : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      rw [hg, hcoeff]
    refine ⟨hg_lam, ?_⟩
    rw [hg_lam, posDef_ofReal_smul_one_iff hd]
    exact hlam_pos

/-- End-to-end pseudo-origin matching for `φ = c √s₂` (`1 ≤ d`, `ζ^{d + 2} = -1`):
the pulled-back Kähler metric `g = J (g_FS^{(π)} + ∂∂̄ (c √s₂)) Jᴴ` equals `λ I_d` and is positive
definite if and only if `0 < λ` and `c = √2 (1 / π - 2λ)`. -/
theorem zero_param_fit_coeff_metric_iff {d : ℕ} (hd : 1 ≤ d) {ζ : ℂ} (hζ : ζ ^ (d + 2) = -1)
    (lam c : ℝ) :
    let grad := fun k : Fin (d + 1) ↦
      MvPolynomial.eval (Fin.cons 1 (affinePseudoOriginVec d ζ))
        (MvPolynomial.pderiv k.succ (fermatPoly (d + 1)))
    let J := hypersurfacePullbackJacobian grad
    let g := J * (normalizedFubiniStudyMatrix (affinePseudoOriginVec d ζ) +
        wirtHessian (fun u ↦ c * Real.sqrt (affineS2 u)) (affinePseudoOriginVec d ζ)) * Jᴴ
    (g = (lam : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) ∧ g.PosDef) ↔
      0 < lam ∧ c = Real.sqrt 2 * (1 / Real.pi - 2 * lam) := by
  intro grad J g
  have hg := pullback_const_sqrt_s2_metric hd hζ c
  change g = _ at hg
  let i0 : Fin d := ⟨0, by omega⟩
  constructor
  · rintro ⟨hlam, hpos⟩
    have hcoeff : 1 / (2 * Real.pi) - (Real.sqrt 2 / 4) * c = lam := by
      have h00 := congrArg Complex.re (congrFun (congrFun (hg.symm.trans hlam) i0) i0)
      simpa [i0] using h00
    have hlam_pos : 0 < lam := by
      rw [hlam, posDef_ofReal_smul_one_iff hd] at hpos
      exact hpos
    exact ⟨hlam_pos, (zero_param_fit_coeff_iff lam c).mp hcoeff⟩
  · rintro ⟨hlam_pos, rfl⟩
    have hcoeff : 1 / (2 * Real.pi) - (Real.sqrt 2 / 4) *
        (Real.sqrt 2 * (1 / Real.pi - 2 * lam)) = lam :=
      (zero_param_fit_coeff_iff lam _).mpr rfl
    have hg_lam : g = (lam : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      rw [hg, hcoeff]
    refine ⟨hg_lam, ?_⟩
    rw [hg_lam, posDef_ofReal_smul_one_iff hd]
    exact hlam_pos

/-- Direct Monge–Ampère matching on a pseudo-origin (`1 ≤ d`, `ζ^{d + 2} = -1`, `0 < κ`, `0 < α`):
with `λ = (κ / (n + 1)²)^{1 / d}` (`n = d + 1`), the pulled-back Kähler metric
`g = J (g_FS^{(π)} + ∂∂̄ √(α s₂)) Jᴴ` is positive definite and satisfies
`det g = κ / ‖∂Q_{d + 1}/∂Z_{d + 1}(1, z₀)‖²` if and only if `λ < 1 / (2π)` and
`α = 2 (1 / π - 2λ)²` (and in that case `g = λ I_d`). -/
theorem zero_param_fit_monge_ampere_iff {d : ℕ} (hd : 1 ≤ d) {ζ : ℂ} (hζ : ζ ^ (d + 2) = -1)
    {κ α : ℝ} (hκ : 0 < κ) (hα : 0 < α) :
    let lam := (κ / ((d + 1 + 1 : ℕ) : ℝ) ^ 2) ^ (1 / (d : ℝ))
    let grad := fun k : Fin (d + 1) ↦
      MvPolynomial.eval (Fin.cons 1 (affinePseudoOriginVec d ζ))
        (MvPolynomial.pderiv k.succ (fermatPoly (d + 1)))
    let J := hypersurfacePullbackJacobian grad
    let g := J * (normalizedFubiniStudyMatrix (affinePseudoOriginVec d ζ) +
        wirtHessian (fun u ↦ Real.sqrt (α * affineS2 u)) (affinePseudoOriginVec d ζ)) * Jᴴ
    (g.PosDef ∧ g.det.re = κ / ‖MvPolynomial.eval (Fin.cons 1 (affinePseudoOriginVec d ζ))
        (MvPolynomial.pderiv (Fin.last d).succ (fermatPoly (d + 1)))‖ ^ 2) ↔
      lam < 1 / (2 * Real.pi) ∧ α = 2 * (1 / Real.pi - 2 * lam) ^ 2 := by
  intro lam grad J g
  let μ : ℝ := 1 / (2 * Real.pi) - Real.sqrt (2 * α) / 4
  have hg : g = (μ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := pullback_sqrt_alpha_s2_metric hd hζ hα
  have hdet : g.det.re = μ ^ d := by
    rw [hg, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, ← Complex.ofReal_pow,
      Complex.ofReal_re]
  have hden : ‖MvPolynomial.eval (Fin.cons 1 (affinePseudoOriginVec d ζ))
      (MvPolynomial.pderiv (Fin.last d).succ (fermatPoly (d + 1)))‖ ^ 2 =
      ((d + 1 + 1 : ℕ) : ℝ) ^ 2 := pderiv_last_affinePseudoOriginVec_norm_sq hζ
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos (div_pos hκ (by positivity)) _
  constructor
  · rintro ⟨hpos, hma⟩
    have hμ_pos : 0 < μ := by
      rw [hg, posDef_ofReal_smul_one_iff hd] at hpos
      exact hpos
    rw [hdet, hden] at hma
    have hμ_eq : μ = lam := by
      dsimp only [lam]
      rw [← hma, ← Real.rpow_natCast μ d, ← Real.rpow_mul hμ_pos.le, mul_one_div_cancel hd_ne,
        Real.rpow_one]
    have hg_lam : g = (lam : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by rw [hg, hμ_eq]
    exact ((zero_param_fit_alpha_iff hd hζ lam hα).mp ⟨hg_lam, hpos⟩).2
  · rintro ⟨hlam_lt, hα_eq⟩
    obtain ⟨hg_lam, hpos⟩ := (zero_param_fit_alpha_iff hd hζ lam hα).mpr ⟨hlam_pos, hlam_lt, hα_eq⟩
    change g = _ at hg_lam
    refine ⟨hpos, ?_⟩
    rw [hg_lam, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, ← Complex.ofReal_pow,
      Complex.ofReal_re, hden]
    dsimp only [lam]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hκ (by positivity)).le,
      one_div_mul_cancel hd_ne, Real.rpow_one]

/-- Counterexample showing that for `φ = √(α s₂)` (`α = 1 / 8 > 0`) on the Fermat torus
(`d = 1`, `ζ = -1`), the pulled-back metric `(1 / (2π) - √(2α) / 4) • 1 = (1 / (2π) - 1 / 8) • 1`
is positive definite yet does not equal the unrooted expression
`(1 / (2π) - (√2 / 4) α) • 1 = (1 / (2π) - √2 / 32) • 1`. -/
theorem not_zero_param_fit_unrooted_alpha :
    let grad := fun k : Fin 2 ↦
      MvPolynomial.eval (Fin.cons 1 (affinePseudoOriginVec 1 (-1)))
        (MvPolynomial.pderiv k.succ (fermatPoly 2))
    let J := hypersurfacePullbackJacobian grad
    let g := J * (normalizedFubiniStudyMatrix (affinePseudoOriginVec 1 (-1)) +
        wirtHessian (fun u ↦ Real.sqrt ((1 / 8 : ℝ) * affineS2 u))
          (affinePseudoOriginVec 1 (-1))) * Jᴴ
    g.PosDef ∧
      g ≠ ((1 / (2 * Real.pi) - (Real.sqrt 2 / 4) * (1 / 8 : ℝ) : ℝ) : ℂ) •
        (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  intro grad J g
  have hg : g = ((1 / (2 * Real.pi) - 1 / 8 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    have h1 := pullback_sqrt_alpha_s2_metric (d := 1) (by omega)
      (by norm_num : (-1 : ℂ) ^ 3 = -1) (by norm_num : (0 : ℝ) < 1 / 8)
    have hsq : Real.sqrt (2 * (1 / 8 : ℝ)) = 1 / 2 := by
      rw [show (2 : ℝ) * (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    change g = _ at h1
    rw [h1, hsq]
    congr 2
    norm_num
  have hcoeff_pos : 0 < 1 / (2 * Real.pi) - 1 / 8 := by
    have hpi : 2 * Real.pi < 8 := by linarith [Real.pi_lt_four]
    have hpi_pos : 0 < 2 * Real.pi := by positivity
    rw [sub_pos, div_lt_div_iff₀ (by norm_num) hpi_pos]
    linarith
  refine ⟨?_, ?_⟩
  · rw [hg, posDef_ofReal_smul_one_iff (by omega : 1 ≤ 1)]
    exact hcoeff_pos
  · intro h
    rw [hg] at h
    have h00 := congrArg Complex.re (congrFun (congrFun h 0) 0)
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Complex.ofReal_re] at h00
    have hsq2_lt : Real.sqrt 2 < 4 := by
      have : Real.sqrt 2 < Real.sqrt 16 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have h16 : Real.sqrt 16 = 4 := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    linarith

end ZeroParamFit

end Papers.arxiv_2412_19778
