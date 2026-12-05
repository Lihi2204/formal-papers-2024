module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: András Némethi, Willem Veys, "Filtrations
   associated with singularities", arXiv:2405.10898, https://arxiv.org/abs/2405.10898. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_10898.HypersurfaceExample
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Three-Dimensional Quadric Hypersurface: Exact Sequence Proof and Limit (Example 4.2)

This module formalizes the short exact sequence of filtered spaces
$$0 \to \mathcal{F}_{I, m}(\ell - m - 2) \xrightarrow{\cdot (xy - z^2)} \mathcal{F}_{I, m}(\ell) \to
  (\mathbb{C}\llbracket x, y, z \rrbracket / (xy - z^2))(\ell) \to 0,$$
the resulting functional equation
$P_{\mathcal{F}_{I, m}}(t) = t^{m+2} P_{\mathcal{F}_{I, m}}(t) + P_{\overline{\mathcal{G}_I}}(t)$,
the second proof of $P_{\mathcal{F}_{I, m}}(t) = (1 - t^2)/((1 - t)^3 (1 - t^{m+2}))$, and
coefficientwise limit stabilization as $m \to \infty$ in Section 4, Example 4.2 (`\label{ex:2}`)
of Némethi and Veys (`arXiv:2405.10898`).

## Main declarations

* `Papers.«arxiv-2405.10898».quadricMulMap`, `Papers.«arxiv-2405.10898».quadricProjMap`,
  `Papers.«arxiv-2405.10898».quadricFiltration_exact`,
  `Papers.«arxiv-2405.10898».quadricGraded_shortExact`: exact sequence of filtered spaces and
  graded pieces induced by multiplication by $xy - z^2$.
* `Papers.«arxiv-2405.10898».poincareSeriesQuadric_functional_eq`,
  `Papers.«arxiv-2405.10898».poincareSeriesQuadric_formula_via_exact_seq`: functional equation and
  second proof of the Poincaré series formula (`eq:NEW`).
* `Papers.«arxiv-2405.10898».poincareSeriesQuadric_coeff_eq_limit`: coefficientwise stabilization
  $\lim_{m \to \infty} P_{\mathcal{F}_{I, m}}(t) = P_{\overline{\mathcal{G}_I}}(t)$.

## Source correspondence

* `main.tex` (`arXiv:2405.10898`, Section `\label{s:ex}`,
  Example `\label{ex:2}`, lines 949–968): `quadricMulMap`, `quadricProjMap`,
  `quadricFiltration_exact`, `quadricGraded_shortExact`, `poincareSeriesQuadric_functional_eq`,
  `poincareSeriesQuadric_formula_via_exact_seq`, `poincareSeriesQuadric_coeff_eq_limit`.
-/

@[expose] public section

open scoped MvPowerSeries.WithPiTopology BigOperators

namespace Papers.arxiv_2405_10898

/-! ### 4.2.5 Short Exact Sequence of Filtered Spaces and Second Proof -/

/-- The induced filtration $(\mathbb{C}\llbracket x, y, z \rrbracket / (xy - z^2))(\ell)$
(`arXiv:2405.10898`, lines 959–961), defined by vanishing of normal form coefficients
$a(i, j, k, 0)$ for $i + j + k < \ell$. -/
noncomputable def quadricQuotientFiltrationSubmodule (ℓ : ℕ) :
    Submodule ℂ (MvPowerSeries (Fin 3) ℂ ⧸ quadricIdeal) :=
  (quadricFiltrationSubmodule ℓ ℓ).map (Submodule.mkQ (quadricIdeal.restrictScalars ℂ))

/-- $\mathbb{Z}$-indexed extension of `quadricQuotientFiltrationSubmodule`. -/
noncomputable def quadricQuotientFiltrationSubmoduleZ (ℓ : ℤ) :
    Submodule ℂ (MvPowerSeries (Fin 3) ℂ ⧸ quadricIdeal) :=
  quadricQuotientFiltrationSubmodule ℓ.toNat

/-- Graded quotient vector space of $\mathbb{C}\llbracket x, y, z \rrbracket / (xy - z^2)$
in degree $\ell \in \mathbb{N}$. -/
abbrev QuadricLimitGradedPiece (ℓ : ℕ) : Type :=
  (quadricQuotientFiltrationSubmodule ℓ) ⧸
    ((quadricQuotientFiltrationSubmodule (ℓ + 1)).comap
      (quadricQuotientFiltrationSubmodule ℓ).subtype)

/-- $\mathbb{Z}$-indexed graded quotient vector space of
$\mathbb{C}\llbracket x, y, z \rrbracket / (xy - z^2)$. -/
abbrev QuadricLimitGradedPieceZ (ℓ : ℤ) : Type :=
  (quadricQuotientFiltrationSubmoduleZ ℓ) ⧸
    ((quadricQuotientFiltrationSubmoduleZ (ℓ + 1)).comap
      (quadricQuotientFiltrationSubmoduleZ ℓ).subtype)

/-- Helper: for $m \ge \ell$, $f \in \mathcal{F}_{I, m}(\ell)$ iff $a_f(i, j, k, 0) = 0$ for all
$i + j + k < \ell$. -/
lemma mem_quadricFiltrationF_of_ge_iff {m ℓ : ℕ} (hm : ℓ ≤ m) (f : MvPowerSeries (Fin 3) ℂ) :
    f ∈ quadricFiltrationF m ℓ ↔
      ∀ (i j : ℕ) (k : Fin 2), i + j + (k : ℕ) < ℓ → normalCoeff f (i, j, k, 0) = 0 := by
  rw [mem_filtration_iff_normalCoeff_eq_zero]
  refine ⟨fun hall i j k hlt ↦ hall i j 0 k (by omega), fun h0 i j l k hlt ↦ ?_⟩
  have hl0 : l = 0 := by nlinarith
  subst hl0; exact h0 i j k (by omega)

/-- Stability of the filtration $\mathcal{F}_{I, m}(\ell)$ for $m \ge \ell$. -/
theorem quadricFiltrationF_stabilizes {m ℓ : ℕ} (hm : ℓ ≤ m) :
    quadricFiltrationF m ℓ = quadricFiltrationF ℓ ℓ := by
  ext f; rw [mem_quadricFiltrationF_of_ge_iff hm, mem_quadricFiltrationF_of_ge_iff le_rfl]

/-- Helper: $\overline{f} \in (\mathbb{C}\llbracket x, y, z \rrbracket / (xy - z^2))(\ell)$
if and only if $a_f(i, j, k, 0) = 0$ for all $i + j + k < \ell$. -/
lemma quotientMk_mem_quadricQuotientFiltration_iff (ℓ : ℕ) (f : MvPowerSeries (Fin 3) ℂ) :
    Ideal.Quotient.mk quadricIdeal f ∈ quadricQuotientFiltrationSubmodule ℓ ↔
      ∀ (i j : ℕ) (k : Fin 2), i + j + (k : ℕ) < ℓ → normalCoeff f (i, j, k, 0) = 0 := by
  rw [← mem_quadricFiltrationF_of_ge_iff le_rfl]
  refine ⟨?_, fun hf ↦ ⟨f, hf, rfl⟩⟩
  rintro ⟨g, hg, hgf⟩
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp ((Submodule.Quotient.eq _).mp hgf)
  have hf_eq : f = g - quadricEq * q := by linear_combination -hq
  change g ∈ quadricFiltrationF ℓ ℓ at hg
  rw [mem_quadricFiltrationF_of_ge_iff le_rfl] at hg ⊢
  intro i j k hlt
  rw [hf_eq, normalCoeff_sub, hg i j k hlt, normalCoeff_quadricEq_mul,
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), sub_zero]

lemma mem_quadricFiltrationFZ_of_quadricEq_mul (m : ℕ) (k : ℤ) {g : MvPowerSeries (Fin 3) ℂ}
    (hg : quadricEq * g ∈ quadricFiltrationFZ m (k + m + 2)) :
    g ∈ quadricFiltrationFZ m k := by
  change g ∈ quadricFiltrationF m k.toNat
  change quadricEq * g ∈ quadricFiltrationF m (k + m + 2).toNat at hg
  rw [mem_filtration_iff_normalCoeff_eq_zero] at hg ⊢
  intro i j l k' hlt
  have h0 := hg i j (l + 1) k' (by rw [Nat.mul_succ]; omega)
  rwa [normalCoeff_quadricEq_mul,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero l)), Nat.add_sub_cancel] at h0

/-- Multiplication by $xy - z^2$ as a $\mathbb{C}$-linear map
$\mathcal{F}_{I, m}(\ell - m - 2) \to \mathcal{F}_{I, m}(\ell)$ (`arXiv:2405.10898`, line 955). -/
noncomputable def quadricMulMap (m : ℕ) (ℓ : ℤ) :
    quadricFiltrationSubmoduleZ m (ℓ - m - 2) →ₗ[ℂ] quadricFiltrationSubmoduleZ m ℓ where
  toFun g := ⟨quadricEq * g.1, by
    change quadricEq * g.1 ∈ quadricFiltrationF m ℓ.toNat
    have hg2 : g.1 ∈ quadricFiltrationF m (ℓ - (m : ℤ) - 2).toNat := g.2
    rw [mem_filtration_iff_normalCoeff_eq_zero] at hg2 ⊢
    intro i j l k hlt; rw [normalCoeff_quadricEq_mul]
    split_ifs with hl0
    · rfl
    · have hmul : (m + 2) * (l - 1) + (m + 2) = (m + 2) * l := by
        rw [← Nat.mul_succ]; congr 1; exact Nat.sub_add_cancel (Nat.pos_of_ne_zero hl0)
      exact hg2 i j (l - 1) k (by omega)⟩
  map_add' a b := Subtype.ext (mul_add quadricEq a.1 b.1)
  map_smul' c a := Subtype.ext (by simp [Algebra.smul_def, mul_left_comm])

@[simp] lemma val_quadricMulMap (m : ℕ) (ℓ : ℤ) (g : quadricFiltrationSubmoduleZ m (ℓ - m - 2)) :
    (quadricMulMap m ℓ g).1 = quadricEq * g.1 := rfl

/-- Quotient projection $\mathcal{F}_{I, m}(\ell) \to
(\mathbb{C}\llbracket x, y, z \rrbracket / (xy - z^2))(\ell)$ (`arXiv:2405.10898`, line 956). -/
noncomputable def quadricProjMap (m : ℕ) (ℓ : ℤ) :
    quadricFiltrationSubmoduleZ m ℓ →ₗ[ℂ] quadricQuotientFiltrationSubmoduleZ ℓ where
  toFun f := ⟨Ideal.Quotient.mk quadricIdeal f.1, by
    rw [quadricQuotientFiltrationSubmoduleZ, quotientMk_mem_quadricQuotientFiltration_iff]
    intro i j k hlt
    exact (mem_filtration_iff_normalCoeff_eq_zero m ℓ.toNat f.1).mp f.2 i j 0 k (by omega)⟩
  map_add' a b := Subtype.ext (map_add _ a.1 b.1)
  map_smul' c a := Subtype.ext (by
    change Ideal.Quotient.mk quadricIdeal (c • a.1) = c • Ideal.Quotient.mk quadricIdeal a.1
    rw [Algebra.smul_def, Algebra.smul_def, map_mul]
    rfl)

@[simp] lemma val_quadricProjMap (m : ℕ) (ℓ : ℤ) (f : quadricFiltrationSubmoduleZ m ℓ) :
    (quadricProjMap m ℓ f).1 = Ideal.Quotient.mk quadricIdeal f.1 := rfl

/-- Injectivity of multiplication by $xy - z^2$ on $\mathcal{F}_{I, m}(\ell - m - 2)$. -/
theorem quadricMulMap_injective (m : ℕ) (ℓ : ℤ) : Function.Injective (quadricMulMap m ℓ) :=
  fun _ _ hab ↦ Subtype.ext (mul_left_cancel₀ quadricEq_ne_zero (congr_arg Subtype.val hab))

/-- Surjectivity of the quotient projection onto
$(\mathbb{C}\llbracket x, y, z \rrbracket / (xy - z^2))(\ell)$. -/
theorem quadricProjMap_surjective (m : ℕ) (ℓ : ℤ) : Function.Surjective (quadricProjMap m ℓ) := by
  rintro ⟨x, hx⟩; obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [quadricQuotientFiltrationSubmoduleZ, quotientMk_mem_quadricQuotientFiltration_iff] at hx
  let q : MvPowerSeries (Fin 3) ℂ := ∑' idx : ℕ × ℕ × Fin 2 × ℕ,
    normalCoeff g (idx.1, idx.2.1, idx.2.2.1, idx.2.2.2 + 1) • normalBasisElem idx
  have hq_coeff : normalCoeff q =
      fun idx ↦ normalCoeff g (idx.1, idx.2.1, idx.2.2.1, idx.2.2.2 + 1) :=
    (normalCoeff_unique q _ (normalForm_summable _).hasSum).symm
  refine ⟨⟨g - quadricEq * q, ?_⟩, Subtype.ext ?_⟩
  · change g - quadricEq * q ∈ quadricFiltrationF m ℓ.toNat
    rw [mem_filtration_iff_normalCoeff_eq_zero]; intro i j l k hlt
    rw [normalCoeff_sub, normalCoeff_quadricEq_mul, hq_coeff]
    split_ifs with hl0
    · subst hl0; rw [sub_zero]; exact hx i j k (by omega)
    · conv_lhs => rw [← Nat.sub_add_cancel (Nat.pos_of_ne_zero hl0)]
      exact sub_self _
  · rw [val_quadricProjMap, Ideal.Quotient.eq, sub_sub_cancel_left]
    exact quadricIdeal.neg_mem (Ideal.mem_span_singleton.mpr ⟨q, rfl⟩)

/-- **Exactness of the filtered sequence** (`arXiv:2405.10898`, lines 955–956):
$0 \to \mathcal{F}_{I, m}(\ell - m - 2) \xrightarrow{\cdot (xy - z^2)} \mathcal{F}_{I, m}(\ell) \to
(\mathbb{C}\llbracket x, y, z \rrbracket / (xy - z^2))(\ell) \to 0$ is exact. -/
theorem quadricFiltration_exact (m : ℕ) (ℓ : ℤ) :
    LinearMap.ker (quadricProjMap m ℓ) = LinearMap.range (quadricMulMap m ℓ) := by
  ext f; simp only [LinearMap.mem_ker, LinearMap.mem_range]
  refine ⟨fun hproj ↦ ?_, ?_⟩
  · obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp
      ((Ideal.Quotient.eq_zero_iff_mem).mp (congr_arg Subtype.val hproj))
    have hf_shift : quadricEq * g ∈ quadricFiltrationFZ m ((ℓ - m - 2) + m + 2) := by
      rw [show ℓ - (m : ℤ) - 2 + m + 2 = ℓ by omega, ← hg]; exact f.2
    exact ⟨⟨g, mem_quadricFiltrationFZ_of_quadricEq_mul m (ℓ - m - 2) hf_shift⟩,
      Subtype.ext hg.symm⟩
  · rintro ⟨g, rfl⟩
    ext; rw [val_quadricProjMap, val_quadricMulMap, ZeroMemClass.coe_zero,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton.mpr ⟨g.1, rfl⟩

/-- Induced multiplication map on graded pieces
$\mathcal{F}_{I, m}(\ell - m - 2)/\mathcal{F}_{I, m}(\ell - m - 1) \to
\mathcal{F}_{I, m}(\ell)/\mathcal{F}_{I, m}(\ell + 1)$. -/
noncomputable def quadricGradedMulMap (m : ℕ) (ℓ : ℤ) :
    QuadricGradedPieceZ m (ℓ - m - 2) →ₗ[ℂ] QuadricGradedPieceZ m ℓ :=
  Submodule.mapQ _ _ (quadricMulMap m ℓ) fun g hg ↦ by
    simp only [Submodule.mem_comap, Submodule.subtype_apply, val_quadricMulMap] at hg ⊢
    rw [show ℓ - (m : ℤ) - 2 + 1 = ℓ + 1 - m - 2 by omega] at hg
    exact (quadricMulMap m (ℓ + 1) ⟨g.1, hg⟩).2

/-- Induced quotient projection on graded pieces
$\mathcal{F}_{I, m}(\ell)/\mathcal{F}_{I, m}(\ell + 1) \to
(\mathbb{C}\llbracket x, y, z \rrbracket / (xy - z^2))(\ell) / (\ell + 1)$. -/
noncomputable def quadricGradedProjMap (m : ℕ) (ℓ : ℤ) :
    QuadricGradedPieceZ m ℓ →ₗ[ℂ] QuadricLimitGradedPieceZ ℓ :=
  Submodule.mapQ _ _ (quadricProjMap m ℓ) fun f hf ↦ by
    simp only [Submodule.mem_comap, Submodule.subtype_apply] at hf ⊢
    exact (quadricProjMap m (ℓ + 1) ⟨f.1, hf⟩).2

/-- Exactness on graded pieces:
$0 \to \mathcal{F}_{I, m}(\ell - m - 2)/\mathcal{F}_{I, m}(\ell - m - 1) \to
\mathcal{F}_{I, m}(\ell)/\mathcal{F}_{I, m}(\ell + 1) \to
(\mathbb{C}\llbracket x, y, z \rrbracket/(xy - z^2))(\ell)/(\ell + 1) \to 0$. -/
theorem quadricGraded_shortExact (m : ℕ) (ℓ : ℤ) :
    Function.Injective (quadricGradedMulMap m ℓ) ∧
      Function.Surjective (quadricGradedProjMap m ℓ) ∧
      LinearMap.ker (quadricGradedProjMap m ℓ) = LinearMap.range (quadricGradedMulMap m ℓ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]; intro x hx
    induction x using Submodule.Quotient.induction_on with
    | H g =>
      change Submodule.Quotient.mk (quadricMulMap m ℓ g) = 0 at hx
      simp only [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
        Submodule.subtype_apply, val_quadricMulMap] at hx ⊢
      have hshift : quadricEq * g.1 ∈ quadricFiltrationFZ m ((ℓ - m - 2 + 1) + m + 2) := by
        rw [show ℓ - (m : ℤ) - 2 + 1 + m + 2 = ℓ + 1 by omega]; exact hx
      exact mem_quadricFiltrationFZ_of_quadricEq_mul m (ℓ - m - 2 + 1) hshift
  · intro y; induction y using Submodule.Quotient.induction_on with
    | H z =>
      obtain ⟨f, hf⟩ := quadricProjMap_surjective m ℓ z
      exact ⟨Submodule.Quotient.mk f,
        by change Submodule.Quotient.mk (quadricProjMap m ℓ f) = Submodule.Quotient.mk z; rw [hf]⟩
  · ext x; simp only [LinearMap.mem_ker, LinearMap.mem_range]
    induction x using Submodule.Quotient.induction_on with
    | H f =>
      constructor
      · intro h0
        change Submodule.Quotient.mk (quadricProjMap m ℓ f) = 0 at h0
        simp only [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
          Submodule.subtype_apply] at h0
        obtain ⟨f₁, hf₁⟩ := quadricProjMap_surjective m (ℓ + 1) ⟨(quadricProjMap m ℓ f).1, h0⟩
        have hf₁_le : f₁.1 ∈ quadricFiltrationSubmoduleZ m ℓ := by
          change f₁.1 ∈ quadricFiltrationF m ℓ.toNat
          have hf₁' : f₁.1 ∈ quadricFiltrationF m (ℓ + 1).toNat := f₁.2
          rw [mem_filtration_iff_normalCoeff_eq_zero] at hf₁' ⊢
          intro i j l k hlt; exact hf₁' i j l k (by omega)
        let d : quadricFiltrationSubmoduleZ m ℓ := ⟨f.1 - f₁.1, Submodule.sub_mem _ f.2 hf₁_le⟩
        have hd_ker : d ∈ LinearMap.ker (quadricProjMap m ℓ) := by
          ext; simp only [val_quadricProjMap, ZeroMemClass.coe_zero]
          rw [map_sub, sub_eq_zero]; exact (congr_arg Subtype.val hf₁).symm
        obtain ⟨g, hg⟩ := (quadricFiltration_exact m ℓ).le hd_ker
        refine ⟨Submodule.Quotient.mk g, ?_⟩
        change Submodule.Quotient.mk (quadricMulMap m ℓ g) = Submodule.Quotient.mk f
        rw [hg, ← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero,
          Submodule.mem_comap, Submodule.subtype_apply, show (d - f).1 = -f₁.1 by dsimp [d]; ring]
        exact Submodule.neg_mem _ f₁.2
      · rintro ⟨y, hy⟩; induction y using Submodule.Quotient.induction_on with
        | H g =>
          rw [← hy]
          change Submodule.Quotient.mk (quadricProjMap m ℓ (quadricMulMap m ℓ g)) = 0
          have h0 : quadricProjMap m ℓ (quadricMulMap m ℓ g) = 0 := by
            rw [← LinearMap.mem_ker, quadricFiltration_exact]; exact ⟨g, rfl⟩
          rw [h0, Submodule.Quotient.mk_zero]

lemma finrank_quadricGradedPieceZ_neg (m : ℕ) {k : ℤ} (hk : k < 0) :
    Module.finrank ℂ (QuadricGradedPieceZ m k) = 0 := by
  have hsub : Subsingleton (QuadricGradedPieceZ m k) := by
    rw [Submodule.Quotient.subsingleton_iff, eq_top_iff]
    intro x _; simp only [Submodule.mem_comap, Submodule.subtype_apply]
    change x.1 ∈ quadricFiltrationF m (k + 1).toNat
    have hx := x.2; change x.1 ∈ quadricFiltrationF m k.toNat at hx
    rwa [show (k + 1).toNat = 0 by omega, ← show k.toNat = 0 by omega]
  exact Module.finrank_zero_of_subsingleton

lemma finrank_quadricGradedPiece_recurrence (m ℓ : ℕ) :
    Module.finrank ℂ (QuadricGradedPiece m ℓ) =
      Module.finrank ℂ (QuadricGradedPieceZ m ((ℓ : ℤ) - m - 2)) +
        Module.finrank ℂ (QuadricLimitGradedPiece ℓ) := by
  have h1 := quadricGraded_shortExact m (ℓ : ℤ)
  have hfin : Module.Finite ℂ (QuadricGradedPieceZ m (ℓ : ℤ)) :=
    Module.Finite.of_basis (quadricQuotientBasis m ℓ)
  have hfr := LinearMap.finrank_range_add_finrank_ker (quadricGradedProjMap m (ℓ : ℤ))
  rw [LinearMap.range_eq_top.mpr h1.2.1, finrank_top, h1.2.2,
    ← (LinearEquiv.ofInjective _ h1.1).finrank_eq] at hfr
  exact hfr.symm.trans (add_comm _ _)

/-- Dimension of `QuadricLimitGradedPiece ℓ` equals `Fintype.card (LimitBasisIndex ℓ)`. -/
lemma finrank_quadricLimitGradedPiece (ℓ : ℕ) :
    Module.finrank ℂ (QuadricLimitGradedPiece ℓ) = Fintype.card (LimitBasisIndex ℓ) := by
  have hrec := finrank_quadricGradedPiece_recurrence ℓ ℓ
  rw [finrank_quadricGradedPieceZ_neg ℓ (by omega), zero_add, finrank_quadricGradedPiece] at hrec
  have hcard := card_quadricBasisIndex_eq ℓ ℓ
  simp only [show ¬(ℓ + 2 ≤ ℓ) by omega, ↓reduceIte, zero_add] at hcard; linarith

/-- **Second proof of the functional equation** (`arXiv:2405.10898`, lines 964–966):
deduced from `quadricGraded_shortExact`,
$P_{\mathcal{F}_{I, m}}(t) = t^{m+2} P_{\mathcal{F}_{I, m}}(t) +
P_{\overline{\mathcal{G}_I}}(t)$. -/
theorem poincareSeriesQuadric_functional_eq (m : ℕ) :
    poincareSeriesQuadric m =
      PowerSeries.X ^ (m + 2) * poincareSeriesQuadric m + poincareSeriesQuadricLimit := by
  ext ℓ; rw [map_add, coeff_X_pow_mul_powerSeries (m + 2) ℓ]
  simp only [coeff_poincareSeriesQuadric, coeff_poincareSeriesQuadricLimit,
    ← finrank_quadricLimitGradedPiece ℓ]
  have hrec := finrank_quadricGradedPiece_recurrence m ℓ
  by_cases hmℓ : m + 2 ≤ ℓ
  · simp only [hmℓ, ↓reduceIte]; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmℓ
    have hfr_d : Module.finrank ℂ (QuadricGradedPieceZ m ((((m + 2) + d : ℕ) : ℤ) - m - 2)) =
        Module.finrank ℂ (QuadricGradedPiece m ((m + 2) + d - (m + 2))) := by
      rw [show (((m + 2) + d : ℕ) : ℤ) - m - 2 = (d : ℤ) by omega, Nat.add_sub_cancel_left]; rfl
    rw [hfr_d] at hrec; exact_mod_cast hrec
  · simp only [hmℓ, ↓reduceIte, zero_add]
    rw [finrank_quadricGradedPieceZ_neg m (by omega), zero_add] at hrec; exact_mod_cast hrec

/-- **Second proof of the Poincaré series formula** (`arXiv:2405.10898`, lines 949–966):
deduced from the exact sequence of filtered spaces (`poincareSeriesQuadric_functional_eq`). -/
theorem poincareSeriesQuadric_formula_via_exact_seq (m : ℕ) :
    (1 - PowerSeries.X) ^ 3 * (1 - PowerSeries.X ^ (m + 2)) * poincareSeriesQuadric m =
      1 - PowerSeries.X ^ 2 := by
  rw [mul_assoc, show (1 - PowerSeries.X ^ (m + 2)) * poincareSeriesQuadric m =
      poincareSeriesQuadricLimit by
    rw [sub_mul, one_mul, sub_eq_iff_eq_add, add_comm]; exact poincareSeriesQuadric_functional_eq m,
    poincareSeriesQuadricLimit_formula]

/-! ### 4.2.6 Limit Stabilization as $m \to \infty$ (`lines 902–903, 968`) -/

/-- **Coefficientwise stabilization of $P_{\mathcal{F}_{I, m}}(t)$** (`arXiv:2405.10898`,
line 968): for every $\ell \in \mathbb{N}$ and all $m \ge \ell$, the $\ell$-th coefficient of
$P_{\mathcal{F}_{I, m}}(t)$ equals that of $P_{\overline{\mathcal{G}_I}}(t)$. -/
theorem poincareSeriesQuadric_coeff_eq_limit {m ℓ : ℕ} (hm : ℓ ≤ m) :
    PowerSeries.coeff ℓ (poincareSeriesQuadric m) =
      PowerSeries.coeff ℓ poincareSeriesQuadricLimit := by
  simp only [coeff_poincareSeriesQuadric, coeff_poincareSeriesQuadricLimit,
    finrank_quadricGradedPiece, card_quadricBasisIndex_eq m ℓ,
    show ¬(m + 2 ≤ ℓ) by omega, ↓reduceIte, zero_add]

end Papers.arxiv_2405_10898
