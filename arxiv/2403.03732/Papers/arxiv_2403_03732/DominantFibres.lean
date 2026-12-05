module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nuno Arala and Sam Chow,
"Expansion properties of polynomials over finite fields", arXiv:2403.03732 (v1),
https://arxiv.org/abs/2403.03732. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.AlgebraicGeometry.AffineSpace.DominantFibers

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ProjectiveHypersurface.SchwartzZippel
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.Spectrum.Prime.Topology

/-!
# Zero-Dimensional Fibres and Finite-Field Image Bounds for Dominant Polynomial Maps

Given natural numbers $D$ and $n$, this module constructs an explicit degree bound depending only
on $(D, n)$ such that for any field $F$ and any dominant polynomial endomorphism
$\varphi = (P_1, \dots, P_n) : \mathbb{A}_F^n \to \mathbb{A}_F^n$ of total degree at most $D$ (or,
equivalently, any algebraically independent tuple $P_1, \dots, P_n \in F[x_1, \dots, x_n]$ of
total degree at most $D$), there is a nonzero polynomial $H \in F[y_1, \dots, y_n]$ of bounded
total degree outside whose vanishing locus every scheme-theoretic and geometric fibre of $\varphi$
is zero-dimensional and uniformly bounded in cardinality by a constant depending only on $(D, n)$.
Combining this fibre bound with the affine Schwartz–Zippel estimate on $\varphi^{-1}(V(H))$ yields
the uniform finite-field box-image lower bound
$$\prod_{i=1}^n |X_i| \le
  k_{D, n} \, |\varphi(X_1 \times \cdots \times X_n)| + B_{D, n} \, q^{n-1}$$
for arbitrary subsets $X_1, \dots, X_n \subseteq \mathbb{F}_q$.

## Main declarations

* `Papers.«arxiv-2403.03732».elimDegreeBound`, `Papers.«arxiv-2403.03732».badLocusDegreeBound`,
  `Papers.«arxiv-2403.03732».fiberMultiplicityBound`,
  `Papers.«arxiv-2403.03732».preimageBadDegreeBound`: explicit constants depending only on
  `(D, n)` governing elimination polynomial degrees, the exceptional hypersurface degree, regular
  fibre cardinality, and the pullback hypersurface degree.
* `Papers.«arxiv-2403.03732».choose_mul_lt_choose_elimDegreeBound`: strict binomial inequality
  ensuring the existence of nontrivial polynomial relations between each coordinate `X k` and
  `P_1, ..., P_n`.
* `Papers.«arxiv-2403.03732».exists_elimination_polynomial_of_algebraicIndependent`:
  construction of a nonzero bounded-degree elimination polynomial `Q_k(T, Y_1, ..., Y_n)`
  vanishing at `(X k, P_1, ..., P_n)` with positive `T`-degree.
* `Papers.«arxiv-2403.03732».denseRange_comap_aeval_iff`,
  `Papers.«arxiv-2403.03732».denseRange_comap_aeval_of_algebraicIndependent`,
  `Papers.«arxiv-2403.03732».isComponentwiseDominant_aeval_iff`: equivalence between dominance of
  an affine polynomial endomorphism and algebraic independence of its coordinate polynomials.
* `Papers.«arxiv-2403.03732».exists_proper_subvariety_zeroDim_fibers_of_algebraicIndependent`,
  `Papers.«arxiv-2403.03732».exists_proper_subvariety_zeroDim_fibers_of_dominant`: existence of a
  proper bounded-degree hypersurface outside which all scheme-theoretic fibres have Krull
  dimension at most `0` and all field-valued fibres over any extension `K / F` are finite of
  uniformly bounded size.
* `Papers.«arxiv-2403.03732».prod_card_le_add_card_image_of_algebraicIndependent`,
  `Papers.«arxiv-2403.03732».prod_card_le_add_card_image_of_dominant`: uniform lower bound on the
  image size of Cartesian boxes under dominant bounded-degree polynomial maps over finite fields.

## Source correspondence

* `main.tex`, `\label{bounddeg}` and `\label{polyrel}`
  (lines 557–576): `Papers.«arxiv-2403.03732».elimDegreeBound`,
  `Papers.«arxiv-2403.03732».choose_mul_lt_choose_elimDegreeBound`,
  `Papers.«arxiv-2403.03732».exists_elimination_polynomial_of_algebraicIndependent`,
  `Papers.«arxiv-2403.03732».isComponentwiseDominant_aeval_iff`,
  `Papers.«arxiv-2403.03732».denseRange_comap_aeval_of_algebraicIndependent`,
  `Papers.«arxiv-2403.03732».badLocusDegreeBound`,
  `Papers.«arxiv-2403.03732».exists_proper_subvariety_zeroDim_fibers_of_algebraicIndependent`,
  `Papers.«arxiv-2403.03732».exists_proper_subvariety_zeroDim_fibers_of_dominant`.
* `main.tex`, `\label{maingen}` proof (lines 590–602) and
  `\label{conc}` proof (lines 706–708): `Papers.«arxiv-2403.03732».fiberMultiplicityBound`,
  `Papers.«arxiv-2403.03732».preimageBadDegreeBound`,
  `Papers.«arxiv-2403.03732».prod_card_le_add_card_image_of_algebraicIndependent`,
  `Papers.«arxiv-2403.03732».prod_card_le_add_card_image_of_dominant`.

-/

public section

namespace Papers.arxiv_2403_03732

open MvPolynomial PaperLib.AlgebraicGeometry.AffineSpace

/-! ### Section 1: Explicit Degree and Multiplicity Bounds -/

section DegreeBounds

/-- Explicit degree bound `M_{D, n} = (n + 1)! (D + 1)^n + n + 1` for the auxiliary polynomial in
`n + 1` variables eliminating one coordinate against `n` polynomials of total degree at most
`D`. -/
def elimDegreeBound (D n : ℕ) : ℕ :=
  (n + 1).factorial * (D + 1) ^ n + n + 1

/-- Definitional unfolding of `elimDegreeBound`. -/
theorem elimDegreeBound_def (D n : ℕ) :
    elimDegreeBound D n = (n + 1).factorial * (D + 1) ^ n + n + 1 := by
  rw [elimDegreeBound]

/-- `elimDegreeBound D n` is always at least `1`. -/
theorem one_le_elimDegreeBound (D n : ℕ) : 1 ≤ elimDegreeBound D n := by
  rw [elimDegreeBound_def]
  omega

/-- `elimDegreeBound D n` is strictly positive for all `D, n : ℕ`. -/
theorem elimDegreeBound_pos (D n : ℕ) : 0 < elimDegreeBound D n :=
  one_le_elimDegreeBound D n

private lemma descFactorial_le_pow (a k : ℕ) : a.descFactorial k ≤ a ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, pow_succ']
    exact Nat.mul_le_mul (Nat.sub_le a k) ih

private lemma descFactorial_mono_left {a b : ℕ} (h : a ≤ b) (k : ℕ) :
    a.descFactorial k ≤ b.descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
    exact Nat.mul_le_mul (Nat.sub_le_sub_right h k) ih

private lemma pow_succ_le_add_descFactorial (a k : ℕ) :
    (a + 1) ^ k ≤ (a + k).descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← add_assoc, Nat.descFactorial_succ]
    have hsub : a + k + 1 - k = a + 1 := by omega
    rw [hsub]
    exact Nat.mul_le_mul_left (a + 1) (ih.trans (descFactorial_mono_left (Nat.le_succ _) k))

/-- For `M = elimDegreeBound D n`, the dimension `(M + n + 1).choose (n + 1)` of polynomials of
total degree at most `M` in `n + 1` variables strictly exceeds the dimension
`(D * M + n).choose n` of polynomials of total degree at most `D * M` in `n` variables. -/
theorem choose_mul_lt_choose_elimDegreeBound (D n : ℕ) :
    (D * elimDegreeBound D n + n).choose n <
      (elimDegreeBound D n + n + 1).choose (n + 1) := by
  set M := elimDegreeBound D n
  have hM_def : M = (n + 1).factorial * (D + 1) ^ n + n + 1 := rfl
  have hM_pos : 0 < M := by omega
  have hchoose_le : (D * M + n).choose n ≤ (D * M + n) ^ n := by
    calc (D * M + n).choose n
        ≤ n.factorial * (D * M + n).choose n :=
          Nat.le_mul_of_pos_left _ (Nat.factorial_pos n)
      _ = (D * M + n).descFactorial n :=
          (Nat.descFactorial_eq_factorial_mul_choose (D * M + n) n).symm
      _ ≤ (D * M + n) ^ n := descFactorial_le_pow (D * M + n) n
  have hlin : D * M + n ≤ (D + 1) * M := by
    rw [add_one_mul]
    omega
  have hpow_le : (D * M + n) ^ n ≤ (D + 1) ^ n * M ^ n := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left hlin n
  have hstrict : ((n + 1).factorial * (D + 1) ^ n) * M ^ n < M ^ (n + 1) := by
    rw [pow_succ']
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos hM_pos)
  have hrhs : (M + 1) ^ (n + 1) ≤ (n + 1).factorial * (M + n + 1).choose (n + 1) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose, add_assoc]
    exact pow_succ_le_add_descFactorial M (n + 1)
  have hmul_lt : (n + 1).factorial * (D * M + n).choose n <
      (n + 1).factorial * (M + n + 1).choose (n + 1) :=
    calc (n + 1).factorial * (D * M + n).choose n
        ≤ (n + 1).factorial * ((D + 1) ^ n * M ^ n) :=
          Nat.mul_le_mul_left _ (hchoose_le.trans hpow_le)
      _ = ((n + 1).factorial * (D + 1) ^ n) * M ^ n := (mul_assoc _ _ _).symm
      _ < M ^ (n + 1) := hstrict
      _ ≤ (M + 1) ^ (n + 1) := Nat.pow_le_pow_left (Nat.le_succ M) (n + 1)
      _ ≤ (n + 1).factorial * (M + n + 1).choose (n + 1) := hrhs
  exact Nat.lt_of_mul_lt_mul_left hmul_lt

/-- Explicit degree bound `C_{D, n} = n * elimDegreeBound (max 1 D) n` for the exceptional
hypersurface in `𝔸^n` outside which a dominant degree-`D` polynomial map has zero-dimensional
fibres. -/
def badLocusDegreeBound (D n : ℕ) : ℕ :=
  n * elimDegreeBound (max 1 D) n

/-- Definitional unfolding of `badLocusDegreeBound`. -/
theorem badLocusDegreeBound_def (D n : ℕ) :
    badLocusDegreeBound D n = n * elimDegreeBound (max 1 D) n := by
  rw [badLocusDegreeBound]

/-- Uniform upper bound `k_{D, n} = (elimDegreeBound (max 1 D) n)^n` on the cardinality of every
regular fibre of a dominant polynomial map `𝔸^n → 𝔸^n` of total degree at most `D`. -/
def fiberMultiplicityBound (D n : ℕ) : ℕ :=
  elimDegreeBound (max 1 D) n ^ n

/-- Definitional unfolding of `fiberMultiplicityBound`. -/
theorem fiberMultiplicityBound_def (D n : ℕ) :
    fiberMultiplicityBound D n = elimDegreeBound (max 1 D) n ^ n := by
  rw [fiberMultiplicityBound]

/-- `fiberMultiplicityBound D n` is always at least `1`. -/
theorem one_le_fiberMultiplicityBound (D n : ℕ) : 1 ≤ fiberMultiplicityBound D n :=
  Nat.one_le_pow n _ (elimDegreeBound_pos (max 1 D) n)

/-- `fiberMultiplicityBound D n` is strictly positive for all `D, n : ℕ`. -/
theorem fiberMultiplicityBound_pos (D n : ℕ) : 0 < fiberMultiplicityBound D n :=
  one_le_fiberMultiplicityBound D n

/-- Explicit degree bound `max 1 D * badLocusDegreeBound D n` on the pullback polynomial `H(P(x))`
cutting out the preimage of the exceptional locus in `𝔸^n`. -/
def preimageBadDegreeBound (D n : ℕ) : ℕ :=
  max 1 D * badLocusDegreeBound D n

/-- Definitional unfolding of `preimageBadDegreeBound`. -/
theorem preimageBadDegreeBound_def (D n : ℕ) :
    preimageBadDegreeBound D n = max 1 D * badLocusDegreeBound D n := by
  rw [preimageBadDegreeBound]

end DegreeBounds

/-! ### Section 2: Bounded-Degree Coordinate Elimination Polynomials -/

section EliminationPolynomial

private lemma totalDegree_aeval_le {σ τ R : Type*} [CommSemiring R]
    {v : σ → MvPolynomial τ R} {D : ℕ} (hv : ∀ i, (v i).totalDegree ≤ D)
    (Q : MvPolynomial σ R) :
    (aeval v Q).totalDegree ≤ D * Q.totalDegree := by
  classical
  conv_lhs => rw [Q.as_sum, map_sum]
  refine (totalDegree_finsetSum Q.support _).trans (Finset.sup_le fun s hs ↦ ?_)
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
  calc (C (Q.coeff s) * ∏ i ∈ s.support, v i ^ s i).totalDegree
      ≤ (C (Q.coeff s)).totalDegree + (∏ i ∈ s.support, v i ^ s i).totalDegree :=
        totalDegree_mul _ _
    _ = (∏ i ∈ s.support, v i ^ s i).totalDegree := by rw [totalDegree_C, zero_add]
    _ ≤ ∑ i ∈ s.support, (v i ^ s i).totalDegree := totalDegree_finsetProd _ _
    _ ≤ ∑ i ∈ s.support, s i * D := Finset.sum_le_sum fun i _ ↦
        (totalDegree_pow (v i) (s i)).trans (Nat.mul_le_mul_left (s i) (hv i))
    _ = (s.sum fun _ e ↦ e) * D := by rw [← Finset.sum_mul]; rfl
    _ ≤ Q.totalDegree * D := Nat.mul_le_mul_right D (le_totalDegree hs)
    _ = D * Q.totalDegree := mul_comm _ _

private lemma finSuccEquiv_rename_succ {R : Type*} [CommSemiring R] {n : ℕ}
    (r : MvPolynomial (Fin n) R) :
    finSuccEquiv R n (rename Fin.succ r) = Polynomial.C r := by
  induction r using MvPolynomial.induction_on with
  | C a =>
    rw [rename_C, ← algebraMap_eq, AlgEquiv.commutes]
    rfl
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, rename_X, map_mul, hp, finSuccEquiv_X_succ, Polynomial.C_mul]

private lemma eval_map_aeval_finSuccEquiv {F A : Type*} [CommRing F] [CommRing A] [Algebra F A]
    {n : ℕ} (x₀ : A) (y : Fin n → A) (Q : MvPolynomial (Fin (n + 1)) F) :
    Polynomial.eval x₀ (Polynomial.map (aeval y).toRingHom (finSuccEquiv F n Q)) =
      aeval (Fin.cases x₀ y) Q := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    have hC : finSuccEquiv F n (C c) = Polynomial.C (C c) := by
      rw [← algebraMap_eq, AlgEquiv.commutes]
      rfl
    rw [hC, Polynomial.map_C, Polynomial.eval_C]
    simp
  | add p₁ p₂ h₁ h₂ =>
    rw [map_add, Polynomial.map_add, Polynomial.eval_add, map_add, h₁, h₂]
  | mul_X p₁ j hp₁ =>
    cases j using Fin.cases with
    | zero =>
      rw [map_mul, finSuccEquiv_X_zero, Polynomial.map_mul, Polynomial.map_X,
        Polynomial.eval_mul, Polynomial.eval_X, map_mul, hp₁, aeval_X, Fin.cases_zero]
    | succ i =>
      rw [map_mul, finSuccEquiv_X_succ, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.eval_mul, Polynomial.eval_C, map_mul, hp₁]
      simp

/-- Given algebraically independent polynomials `P : Fin n → MvPolynomial (Fin n) F` of total
degree at most `D` over a field `F`, for each coordinate `k : Fin n` there exists a nonzero
polynomial `Q` in `n + 1` variables of total degree at most `elimDegreeBound (max 1 D) n` such
that `Q(X k, P_1, ..., P_n) = 0` and `finSuccEquiv F n Q` has positive degree in the eliminated
variable (hence nonzero leading coefficient in `MvPolynomial (Fin n) F`). -/
theorem exists_elimination_polynomial_of_algebraicIndependent {F : Type*} [Field F] {D n : ℕ}
    {P : Fin n → MvPolynomial (Fin n) F} (hP_ind : AlgebraicIndependent F P)
    (hP_deg : ∀ i, (P i).totalDegree ≤ D) (k : Fin n) :
    ∃ Q : MvPolynomial (Fin (n + 1)) F,
      Q ≠ 0 ∧
      Q.totalDegree ≤ elimDegreeBound (max 1 D) n ∧
      aeval (Fin.cases (X k) P) Q = 0 ∧
      1 ≤ (finSuccEquiv F n Q).natDegree ∧
      (finSuccEquiv F n Q).natDegree ≤ elimDegreeBound (max 1 D) n ∧
      (finSuccEquiv F n Q).leadingCoeff ≠ 0 ∧
      (finSuccEquiv F n Q).leadingCoeff.totalDegree ≤ elimDegreeBound (max 1 D) n := by
  set D' := max 1 D
  set M := elimDegreeBound D' n
  let v : Fin (n + 1) → MvPolynomial (Fin n) F := Fin.cases (X k) P
  have hv_deg : ∀ j, (v j).totalDegree ≤ D' := by
    intro j
    cases j using Fin.cases with
    | zero =>
      simp only [v, Fin.cases_zero, totalDegree_X]
      exact le_max_left 1 D
    | succ i =>
      simp only [v, Fin.cases_succ]
      exact (hP_deg i).trans (le_max_right 1 D)
  let Φ : restrictTotalDegree (Fin (n + 1)) F M →ₗ[F] restrictTotalDegree (Fin n) F (D' * M) :=
    { toFun := fun Q ↦ ⟨aeval v Q.1, (mem_restrictTotalDegree _ _ _).mpr <|
        (totalDegree_aeval_le hv_deg Q.1).trans
          (Nat.mul_le_mul_left D' ((mem_restrictTotalDegree _ _ _).mp Q.2))⟩
      map_add' := fun Q₁ Q₂ ↦ Subtype.ext (map_add (aeval v) Q₁.1 Q₂.1)
      map_smul' := fun c Q ↦ Subtype.ext (map_smul (aeval v) c Q.1) }
  have hnot_inj : ¬ Function.Injective Φ := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [TauCeti.finrank_restrictTotalDegree, TauCeti.finrank_restrictTotalDegree,
      Fintype.card_fin, Fintype.card_fin] at hle
    exact (choose_mul_lt_choose_elimDegreeBound D' n).not_ge hle
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hnot_inj
  push Not at hnot_inj
  obtain ⟨⟨Q, hQ_mem⟩, hQ_ker, hQ_ne_sub⟩ := hnot_inj
  have hQ_ne : Q ≠ 0 := fun h0 ↦ hQ_ne_sub (Subtype.ext h0)
  have hQ_deg : Q.totalDegree ≤ M := (mem_restrictTotalDegree _ _ _).mp hQ_mem
  have hQ_eval : aeval v Q = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hQ_ker)
  set q := finSuccEquiv F n Q
  have hq_pos : 1 ≤ q.natDegree := by
    by_contra hlt
    have hdeg0 : q.natDegree = 0 := by omega
    let r : MvPolynomial (Fin n) F := q.coeff 0
    have hq_C : q = Polynomial.C r := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hQ_ren : Q = rename Fin.succ r := (finSuccEquiv F n).injective <| by
      rw [finSuccEquiv_rename_succ, ← hq_C]
    have hr_eval : aeval P r = 0 := by
      have h1 : aeval v (rename Fin.succ r) = aeval P r := by
        rw [aeval_rename]
        rfl
      rw [← h1, ← hQ_ren, hQ_eval]
    have hr0 : r = 0 := hP_ind.eq_zero_of_aeval_eq_zero r hr_eval
    exact hQ_ne (by rw [hQ_ren, hr0, map_zero])
  have hq_ne : q ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hq_pos
    omega
  have hL_ne : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq_ne
  have hsum_deg : q.leadingCoeff.totalDegree + q.natDegree ≤ M :=
    (totalDegree_coeff_finSuccEquiv_add_le Q q.natDegree hL_ne).trans hQ_deg
  exact ⟨Q, hQ_ne, hQ_deg, hQ_eval, hq_pos,
    Nat.le_trans (Nat.le_add_left _ _) hsum_deg, hL_ne,
    Nat.le_trans (Nat.le_add_right _ _) hsum_deg⟩

end EliminationPolynomial

/-! ### Section 3: Spectral Dominance and Zero-Dimensional Fibre Theorem -/

section DominantFibers

/-- Over a field `F`, the spectral morphism `Spec(aeval P) : 𝔸_F^n → 𝔸_F^n` has dense range if and
only if the coordinate polynomials `P_1, ..., P_n` are algebraically independent over `F`. -/
theorem denseRange_comap_aeval_iff {F : Type*} [Field F] {n : ℕ}
    (P : Fin n → MvPolynomial (Fin n) F) :
    DenseRange (PrimeSpectrum.comap (aeval (R := F) P).toRingHom) ↔
      AlgebraicIndependent F P := by
  rw [RingHom.denseRange_comap_iff_injective, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    algebraicIndependent_iff_injective_aeval]

/-- If `P : Fin n → MvPolynomial (Fin n) F` is algebraically independent over a field `F`, then
the induced morphism `PrimeSpectrum.comap (aeval P).toRingHom` on affine `n`-space has dense
range. -/
theorem denseRange_comap_aeval_of_algebraicIndependent {F : Type*} [Field F] {n : ℕ}
    {P : Fin n → MvPolynomial (Fin n) F} (hP : AlgebraicIndependent F P) :
    DenseRange (PrimeSpectrum.comap (aeval (R := F) P).toRingHom) :=
  (denseRange_comap_aeval_iff P).mpr hP

/-- For any field `F`, degree bound `D`, dimension `n`, and algebraically independent tuple
`P : Fin n → MvPolynomial (Fin n) F` with `(P i).totalDegree ≤ D`, there exists a nonzero
polynomial `H : MvPolynomial (Fin n) F` of total degree at most `badLocusDegreeBound D n` defining
a proper Zariski-closed subset (both in `PrimeSpectrum` and on `AlgebraicClosure F`-points)
outside which every scheme-theoretic fibre over `F` has Krull dimension at most `0` and every
`K`-rational fibre over any field extension `K / F` is finite of cardinality at most
`elimDegreeBound (max 1 D) n ^ n`. -/
theorem exists_proper_subvariety_zeroDim_fibers_of_algebraicIndependent.{u} {F : Type u} [Field F]
    {D n : ℕ} {P : Fin n → MvPolynomial (Fin n) F} (hP_ind : AlgebraicIndependent F P)
    (hP_deg : ∀ i, (P i).totalDegree ≤ D) :
    ∃ H : MvPolynomial (Fin n) F,
      H ≠ 0 ∧
      H.totalDegree ≤ badLocusDegreeBound D n ∧
      PrimeSpectrum.zeroLocus ({H} : Set (MvPolynomial (Fin n) F)) ≠ Set.univ ∧
      {y : Fin n → AlgebraicClosure F |
        eval y (H.map (algebraMap F (AlgebraicClosure F))) = 0} ≠ Set.univ ∧
      (∀ y : Fin n → F, eval y H ≠ 0 →
        ringKrullDim
          (MvPolynomial (Fin n) F ⧸ Ideal.span (Set.range fun i : Fin n ↦ P i - C (y i))) ≤ 0) ∧
      (∀ (K : Type u) [Field K] [Algebra F K] (y : Fin n → K),
        eval y (H.map (algebraMap F K)) ≠ 0 →
          {x : Fin n → K | ∀ i, eval x ((P i).map (algebraMap F K)) = y i}.Finite ∧
          {x : Fin n → K | ∀ i, eval x ((P i).map (algebraMap F K)) = y i}.ncard ≤
            elimDegreeBound (max 1 D) n ^ n) := by
  classical
  set M := elimDegreeBound (max 1 D) n
  choose Q hQ_ne hQ_deg hQ_eval hq_pos hq_deg hL_ne hL_deg using
    exists_elimination_polynomial_of_algebraicIndependent hP_ind hP_deg
  let q : Fin n → Polynomial (MvPolynomial (Fin n) F) := fun k ↦ finSuccEquiv F n (Q k)
  let L : Fin n → MvPolynomial (Fin n) F := fun k ↦ (q k).leadingCoeff
  let H : MvPolynomial (Fin n) F := ∏ k : Fin n, L k
  have hH_ne : H ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ hL_ne k
  have hH_deg : H.totalDegree ≤ badLocusDegreeBound D n := by
    calc H.totalDegree
        ≤ ∑ k : Fin n, (L k).totalDegree := totalDegree_finsetProd Finset.univ L
      _ ≤ ∑ _k : Fin n, M := Finset.sum_le_sum fun k _ ↦ hL_deg k
      _ = badLocusDegreeBound D n := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
            badLocusDegreeBound_def]
  have hspec_proper :
      PrimeSpectrum.zeroLocus ({H} : Set (MvPolynomial (Fin n) F)) ≠ Set.univ := by
    intro huniv
    have hbot : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (MvPolynomial (Fin n) F)) ∈
        PrimeSpectrum.zeroLocus ({H} : Set (MvPolynomial (Fin n) F)) := by
      rw [huniv]
      trivial
    exact hH_ne (Ideal.mem_bot.mp (hbot (Set.mem_singleton H)))
  have halg_proper :
      {y : Fin n → AlgebraicClosure F |
        eval y (H.map (algebraMap F (AlgebraicClosure F))) = 0} ≠ Set.univ := by
    intro huniv
    have hmap_ne : H.map (algebraMap F (AlgebraicClosure F)) ≠ 0 := fun h0 ↦
      hH_ne (map_injective _ (algebraMap F (AlgebraicClosure F)).injective
        (h0.trans (map_zero _).symm))
    apply hmap_ne
    refine MvPolynomial.funext fun y ↦ ?_
    have hy : y ∈ {z : Fin n → AlgebraicClosure F |
        eval z (H.map (algebraMap F (AlgebraicClosure F))) = 0} := by
      rw [huniv]
      trivial
    simpa using hy
  have hkrull : ∀ y : Fin n → F, eval y H ≠ 0 →
      ringKrullDim
        (MvPolynomial (Fin n) F ⧸ Ideal.span (Set.range fun i : Fin n ↦ P i - C (y i))) ≤ 0 := by
    intro y hyH
    let I : Ideal (MvPolynomial (Fin n) F) := Ideal.span (Set.range fun i : Fin n ↦ P i - C (y i))
    let A := MvPolynomial (Fin n) F ⧸ I
    have hyL : ∀ k : Fin n, eval y (L k) ≠ 0 := by
      rw [show eval y H = ∏ k : Fin n, eval y (L k) by simp [H]] at hyH
      exact fun k ↦ (Finset.prod_ne_zero_iff.mp hyH) k (Finset.mem_univ k)
    let xA : Fin n → A := fun i ↦ Ideal.Quotient.mk I (X i)
    have haeval_xA : aeval xA = Ideal.Quotient.mkₐ F I := by
      ext i
      rw [aeval_X]
      rfl
    have hxA_P : ∀ i : Fin n, aeval xA (P i) = algebraMap F A (y i) := fun i ↦ by
      rw [haeval_xA]
      change Ideal.Quotient.mk I (P i) = Ideal.Quotient.mk I (C (y i))
      rw [Ideal.Quotient.eq]
      exact Ideal.subset_span ⟨i, rfl⟩
    have hxA_int : ∀ k : Fin n, IsIntegral F (xA k) := fun k ↦ by
      let pk : Polynomial F := Polynomial.map (eval y) (q k)
      have hpk_coeff : pk.coeff (q k).natDegree = eval y (L k) := by
        simp [pk, L]
      have hpk_deg_le : pk.natDegree ≤ (q k).natDegree := Polynomial.natDegree_map_le
      have hpk_deg_ge : (q k).natDegree ≤ pk.natDegree :=
        Polynomial.le_natDegree_of_ne_zero (hpk_coeff ▸ hyL k)
      have hpk_lead : pk.leadingCoeff = eval y (L k) := by
        rw [Polynomial.leadingCoeff, le_antisymm hpk_deg_le hpk_deg_ge, hpk_coeff]
      have hpk_eval_A : Polynomial.aeval (xA k) pk = 0 := by
        have hrel := eval_map_aeval_finSuccEquiv (xA k) (fun i ↦ algebraMap F A (y i)) (Q k)
        have hrhs : aeval (Fin.cases (xA k) (fun i ↦ algebraMap F A (y i))) (Q k) = 0 := by
          have hfun : (Fin.cases (xA k) (fun i ↦ algebraMap F A (y i)) : Fin (n + 1) → A) =
              fun j ↦ aeval xA (Fin.cases (X k) P j) := by
            ext j
            cases j using Fin.cases with
            | zero => simp
            | succ i => simp [hxA_P i]
          rw [hfun, ← comp_aeval_apply, hQ_eval k, map_zero]
        have hmap_eq : Polynomial.map (aeval (fun i ↦ algebraMap F A (y i))).toRingHom (q k) =
            Polynomial.map (algebraMap F A) pk := by
          rw [Polynomial.map_map]
          congr 1
          apply MvPolynomial.ringHom_ext
          · intro c
            simp
          · intro i
            simp
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, ← hmap_eq, hrel, hrhs]
      refine ⟨Polynomial.C (eval y (L k))⁻¹ * pk, ?_, ?_⟩
      · rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hpk_lead,
          inv_mul_cancel₀ (hyL k)]
      · rw [← Polynomial.aeval_def, map_mul, Polynomial.aeval_C, hpk_eval_A, mul_zero]
    have halg_int : Algebra.IsIntegral F A := ⟨fun a ↦ by
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
      induction f using MvPolynomial.induction_on with
      | C c => exact isIntegral_algebraMap
      | add f₁ f₂ h₁ h₂ => rw [map_add]; exact h₁.add h₂
      | mul_X f₁ k hf₁ => rw [map_mul]; exact hf₁.mul (hxA_int k)⟩
    have hkrull0 : Ring.KrullDimLE 0 A := Ring.krullDimLE_zero_iff.mpr fun J hJ ↦ by
      have : J.IsPrime := hJ
      rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
      exact (Algebra.IsIntegral.isField_iff_isField
        (algebraMap F (A ⧸ J)).injective).mp (Field.toIsField F)
    simpa using Ring.krullDimLE_iff.mp hkrull0
  have hfib : ∀ (K : Type u) [Field K] [Algebra F K] (y : Fin n → K),
      eval y (H.map (algebraMap F K)) ≠ 0 →
        {x : Fin n → K | ∀ i, eval x ((P i).map (algebraMap F K)) = y i}.Finite ∧
        {x : Fin n → K | ∀ i, eval x ((P i).map (algebraMap F K)) = y i}.ncard ≤ M ^ n := by
    intro K _ _ y hyH
    have hyL : ∀ k : Fin n, aeval y (L k) ≠ 0 := by
      rw [eval_map, ← aeval_def, show aeval y H = ∏ k : Fin n, aeval y (L k) by simp [H]] at hyH
      exact fun k ↦ (Finset.prod_ne_zero_iff.mp hyH) k (Finset.mem_univ k)
    let p : Fin n → Polynomial K := fun k ↦ Polynomial.map (aeval y).toRingHom (q k)
    have hp_ne : ∀ k : Fin n, p k ≠ 0 := fun k h0 ↦ hyL k <| by
      have hc := congrArg (fun f : Polynomial K ↦ f.coeff (q k).natDegree) h0
      simpa [p, L] using hc
    have hp_deg : ∀ k : Fin n, (p k).natDegree ≤ M := fun k ↦
      Polynomial.natDegree_map_le.trans (hq_deg k)
    let B : Finset (Fin n → K) := Fintype.piFinset fun k : Fin n ↦ (p k).roots.toFinset
    have hsub : {x : Fin n → K | ∀ i, eval x ((P i).map (algebraMap F K)) = y i} ⊆
        (B : Set (Fin n → K)) := by
      intro x hx
      rw [Finset.mem_coe, Fintype.mem_piFinset]
      intro k
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (hp_ne k), Polynomial.IsRoot]
      have hx_aeval : ∀ i : Fin n, aeval x (P i) = y i := fun i ↦ by
        simpa [eval_map, aeval_def] using hx i
      have hfun : (Fin.cases (x k) y : Fin (n + 1) → K) =
          fun j ↦ aeval x (Fin.cases (X k) P j) := by
        ext j
        cases j using Fin.cases with
        | zero => simp
        | succ i => simp [hx_aeval i]
      rw [eval_map_aeval_finSuccEquiv (x k) y (Q k), hfun, ← comp_aeval_apply, hQ_eval k,
        map_zero]
    refine ⟨B.finite_toSet.subset hsub, ?_⟩
    calc {x : Fin n → K | ∀ i, eval x ((P i).map (algebraMap F K)) = y i}.ncard
        ≤ (B : Set (Fin n → K)).ncard := Set.ncard_le_ncard hsub B.finite_toSet
      _ = B.card := Set.ncard_coe_finset B
      _ = ∏ k : Fin n, (p k).roots.toFinset.card := Fintype.card_piFinset _
      _ ≤ ∏ _k : Fin n, M := Finset.prod_le_prod fun k _ ↦
          (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' (p k)).trans (hp_deg k))
      _ = M ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact ⟨H, hH_ne, hH_deg, hspec_proper, halg_proper, hkrull, hfib⟩

end DominantFibers

/-! ### Section 4: Finite-Field Dominant Polynomial Image Bound -/

section FiniteFieldImageBound

/-- Over a finite field `F`, for any algebraically independent tuple
`P : Fin n → MvPolynomial (Fin n) F` of total degree at most `D` and any family of subsets
`X : Fin n → Finset F`, the box size `∏ i, (X i).card` is bounded above by
`fiberMultiplicityBound D n` times the image size of `∏ i, X i` under `x ↦ (eval x (P i))_i`,
plus `preimageBadDegreeBound D n * Fintype.card F ^ (n - 1)`. -/
theorem prod_card_le_add_card_image_of_algebraicIndependent {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {D n : ℕ} {P : Fin n → MvPolynomial (Fin n) F}
    (hP_ind : AlgebraicIndependent F P) (hP_deg : ∀ i, (P i).totalDegree ≤ D)
    (X : Fin n → Finset F) :
    ∏ i : Fin n, (X i).card ≤
      fiberMultiplicityBound D n *
        ((Fintype.piFinset X).image (fun x i ↦ eval x (P i))).card +
      preimageBadDegreeBound D n * Fintype.card F ^ (n - 1) := by
  obtain ⟨H, hH_ne, hH_deg, -, -, -, hfib⟩ :=
    exists_proper_subvariety_zeroDim_fibers_of_algebraicIndependent hP_ind hP_deg
  let G : MvPolynomial (Fin n) F := aeval P H
  have hG_ne : G ≠ 0 := fun h0 ↦ hH_ne (hP_ind.eq_zero_of_aeval_eq_zero H h0)
  have hG_deg : G.totalDegree ≤ preimageBadDegreeBound D n :=
    (totalDegree_aeval_le (fun i ↦ (hP_deg i).trans (le_max_right 1 D)) H).trans
      (Nat.mul_le_mul_left (max 1 D) hH_deg)
  let φ : (Fin n → F) → (Fin n → F) := fun x i ↦ eval x (P i)
  have heval_G : ∀ x : Fin n → F, eval x G = eval (φ x) H := fun x ↦ by
    simpa [G, φ, aeval_eq_eval] using aeval_bind₁ x P H
  let S : Finset (Fin n → F) := Fintype.piFinset X
  let Good : Finset (Fin n → F) := S.filter fun x ↦ eval x G ≠ 0
  let Bad : Finset (Fin n → F) := S.filter fun x ↦ ¬ eval x G ≠ 0
  have hsplit : S.card = Good.card + Bad.card :=
    (Finset.card_filter_add_card_filter_not _).symm
  have hbad_le : Bad.card ≤ preimageBadDegreeBound D n * Fintype.card F ^ (n - 1) := by
    have hsub_bad : Bad ⊆ Finset.univ.filter fun x : Fin n → F ↦ eval x G = 0 := by
      intro x hx
      simp only [Bad, Finset.mem_filter, Finset.mem_univ, not_not, true_and] at hx ⊢
      exact hx.2
    calc Bad.card
        ≤ (Finset.univ.filter fun x : Fin n → F ↦ eval x G = 0).card :=
          Finset.card_le_card hsub_bad
      _ = Fintype.card {x : Fin n → F // eval x G = 0} := (Fintype.card_subtype _).symm
      _ ≤ G.totalDegree * Fintype.card F ^ (Fintype.card (Fin n) - 1) :=
          card_affineZero_le_totalDegree_mul_pow hG_ne
      _ ≤ preimageBadDegreeBound D n * Fintype.card F ^ (n - 1) := by
          rw [Fintype.card_fin]
          exact Nat.mul_le_mul_right _ hG_deg
  have hgood_le : Good.card ≤ fiberMultiplicityBound D n * (S.image φ).card := by
    have hfiber_le : ∀ y ∈ Good.image φ,
        (Good.filter fun x ↦ φ x = y).card ≤ fiberMultiplicityBound D n := by
      intro y hy
      obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hy
      have hx₀G : eval x₀ G ≠ 0 := (Finset.mem_filter.mp hx₀).2
      have hyH : eval (φ x₀) (H.map (algebraMap F F)) ≠ 0 := by
        rwa [Algebra.algebraMap_self, MvPolynomial.map_id, ← heval_G x₀]
      obtain ⟨hfin_y, hncard_y⟩ := hfib F (φ x₀) hyH
      have hsub_y : ((Good.filter fun x ↦ φ x = φ x₀ : Finset (Fin n → F)) :
          Set (Fin n → F)) ⊆
          {x : Fin n → F | ∀ i, eval x ((P i).map (algebraMap F F)) = φ x₀ i} := by
        intro x hx
        rw [Finset.mem_coe, Finset.mem_filter] at hx
        intro i
        rw [Algebra.algebraMap_self, MvPolynomial.map_id]
        exact congrFun hx.2 i
      calc (Good.filter fun x ↦ φ x = φ x₀).card
          = ((Good.filter fun x ↦ φ x = φ x₀ : Finset (Fin n → F)) : Set (Fin n → F)).ncard :=
            (Set.ncard_coe_finset _).symm
        _ ≤ {x : Fin n → F | ∀ i, eval x ((P i).map (algebraMap F F)) = φ x₀ i}.ncard :=
            Set.ncard_le_ncard hsub_y hfin_y
        _ ≤ fiberMultiplicityBound D n := hncard_y
    calc Good.card
        = ∑ x ∈ Good, 1 := Finset.card_eq_sum_ones Good
      _ = ∑ y ∈ Good.image φ, ∑ _x ∈ Good.filter (fun x ↦ φ x = y), 1 :=
          (Finset.sum_fiberwise_of_maps_to (fun _ hx ↦ Finset.mem_image_of_mem φ hx) _).symm
      _ = ∑ y ∈ Good.image φ, (Good.filter fun x ↦ φ x = y).card := by simp
      _ ≤ ∑ _y ∈ Good.image φ, fiberMultiplicityBound D n := Finset.sum_le_sum hfiber_le
      _ = fiberMultiplicityBound D n * (Good.image φ).card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ fiberMultiplicityBound D n * (S.image φ).card :=
          Nat.mul_le_mul_left _ (Finset.card_le_card
            (Finset.image_subset_image (Finset.filter_subset _ S)))
  rw [← Fintype.card_piFinset X, hsplit]
  exact Nat.add_le_add hgood_le hbad_le

end FiniteFieldImageBound

/-! ### Section 5: Affine-Space Dominance Formulation -/

section AffineSpaceDominance

/-- A polynomial endomorphism `aeval P : MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin n) F` of
affine `n`-space over a field `F` is componentwise dominant if and only if the coordinate
polynomials `P : Fin n → MvPolynomial (Fin n) F` are algebraically independent over `F`. -/
theorem isComponentwiseDominant_aeval_iff {F : Type*} [Field F] {n : ℕ}
    (P : Fin n → MvPolynomial (Fin n) F) :
    IsComponentwiseDominant (aeval (R := F) P) ↔ AlgebraicIndependent F P := by
  rw [isComponentwiseDominant_iff, IsDomain.minimalPrimes_eq_singleton_bot,
    Set.forall_mem_singleton, algebraicIndependent_iff_injective_aeval]
  refine ⟨fun h p q hpq ↦ h ?_, fun h p q hpq ↦ h ?_⟩
  · rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hpq]
  · rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Ideal.Quotient.eq, Ideal.mem_bot, sub_eq_zero] at hpq
    exact hpq

/-- For any field `F`, degree bound `D`, dimension `n`, and componentwise-dominant polynomial
endomorphism `aeval P` of `𝔸_F^n` with `(P i).totalDegree ≤ D`, there exists a nonzero polynomial
`H : MvPolynomial (Fin n) F` of total degree at most `badLocusDegreeBound D n` cutting out a
proper subvariety (both in `PrimeSpectrum` and on `AlgebraicClosure F`-points) outside which every
scheme-theoretic fibre over `F` has Krull dimension at most `0` and every `K`-rational fibre over
any field extension `K / F` is finite of cardinality at most `elimDegreeBound (max 1 D) n ^ n`. -/
theorem exists_proper_subvariety_zeroDim_fibers_of_dominant.{u} {F : Type u} [Field F] {D n : ℕ}
    {P : Fin n → MvPolynomial (Fin n) F} (hP_dom : IsComponentwiseDominant (aeval (R := F) P))
    (hP_deg : ∀ i, (P i).totalDegree ≤ D) :
    ∃ H : MvPolynomial (Fin n) F,
      H ≠ 0 ∧
      H.totalDegree ≤ badLocusDegreeBound D n ∧
      PrimeSpectrum.zeroLocus ({H} : Set (MvPolynomial (Fin n) F)) ≠ Set.univ ∧
      {y : Fin n → AlgebraicClosure F |
        eval y (H.map (algebraMap F (AlgebraicClosure F))) = 0} ≠ Set.univ ∧
      (∀ y : Fin n → F, eval y H ≠ 0 →
        ringKrullDim
          (MvPolynomial (Fin n) F ⧸ Ideal.span (Set.range fun i : Fin n ↦ P i - C (y i))) ≤ 0) ∧
      (∀ (K : Type u) [Field K] [Algebra F K] (y : Fin n → K),
        eval y (H.map (algebraMap F K)) ≠ 0 →
          {x : Fin n → K | ∀ i, eval x ((P i).map (algebraMap F K)) = y i}.Finite ∧
          {x : Fin n → K | ∀ i, eval x ((P i).map (algebraMap F K)) = y i}.ncard ≤
            elimDegreeBound (max 1 D) n ^ n) :=
  exists_proper_subvariety_zeroDim_fibers_of_algebraicIndependent
    ((isComponentwiseDominant_aeval_iff P).mp hP_dom) hP_deg

/-- Componentwise-dominant formulation of the finite-field box-image lower bound: over a finite
field `F`, for any componentwise-dominant polynomial endomorphism `aeval P` of `𝔸_F^n` with
`(P i).totalDegree ≤ D` and any family of subsets `X : Fin n → Finset F`, the box size
`∏ i, (X i).card` is at most `fiberMultiplicityBound D n` times the image size plus
`preimageBadDegreeBound D n * Fintype.card F ^ (n - 1)`. -/
theorem prod_card_le_add_card_image_of_dominant {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {D n : ℕ} {P : Fin n → MvPolynomial (Fin n) F}
    (hP_dom : IsComponentwiseDominant (aeval (R := F) P))
    (hP_deg : ∀ i, (P i).totalDegree ≤ D) (X : Fin n → Finset F) :
    ∏ i : Fin n, (X i).card ≤
      fiberMultiplicityBound D n *
        ((Fintype.piFinset X).image (fun x i ↦ eval x (P i))).card +
      preimageBadDegreeBound D n * Fintype.card F ^ (n - 1) :=
  prod_card_le_add_card_image_of_algebraicIndependent
    ((isComponentwiseDominant_aeval_iff P).mp hP_dom) hP_deg X

end AffineSpaceDominance

end Papers.arxiv_2403_03732
