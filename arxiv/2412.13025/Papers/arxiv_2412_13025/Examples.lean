module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianira N. Alfarano, Eimear Byrne, Andrew
   Fulcher, "The Free Product of $q$-Matroids", arXiv:2412.13025,
   https://arxiv.org/abs/2412.13025, DOI: https://doi.org/10.37236/13647. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_13025.UniformRepresentability
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.RingTheory.AdjoinRoot

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Concrete Computational Examples (Example 5.17 and Section 5.2)

This module formalizes the Section 5.2 computational examples of Alfarano, Byrne, and Fulcher
(*The Free Product of $q$-Matroids*, `arXiv:2412.13025`):

1. **Example 5.17** (`ex:dependence_from_Gi`): over $\mathbb{F}_{2^4} = \mathbb{F}_2(\alpha)$ with
   $\alpha^4 = \alpha + 1$, the matrix with $G_1 = (1, \alpha)$, $G_2 = (1, \alpha^4)$, and
   $x_2 = \alpha^{11}$ represents $\mathcal{U}_{1,2}(2) \square \mathcal{U}_{1,2}(2)$ (yielding a
   $2$-club of rank $4$ in $\mathrm{PG}(1, 2^4)$), whereas with $G_2 = (1, \alpha^2)$ no choice of
   $x_2 \in \mathbb{F}_{2^4}$ yields a representation.
2. **Section 5.2 final construction**: over $\mathbb{F}_{2^7} = \mathbb{F}_2(\alpha)$ with
   $\alpha^7 + \alpha + 1 = 0$, the matrix with $G_1 = (1, \alpha)$,
   $G_2 = (1, \alpha^2, \alpha^8)$, and $X = (0, \alpha^{36}, \alpha^{24})$ represents
   $\mathcal{U}_{1,2}(2) \square \mathcal{U}_{1,3}(2)$ and yields a $2$-club of rank $5$ in
   $\mathrm{PG}(1, 2^7)$.

All proofs use standard Lean axioms only.
-/

namespace Papers.arxiv_2412_13025

public section

noncomputable section

open scoped LinearAlgebra.Projectivization

/-! ### 1. Shared Algebraic and Geometric Helpers -/

section SharedHelpers

/-- The left-block coordinate subspace $\mathbb{F}_2^{n_1} \oplus \mathbf{0} \le
\mathbb{F}_2^{n_1 + n_2}$. -/
def finLeftSubmodule (n₁ n₂ : ℕ) : Submodule (ZMod 2) (Fin (n₁ + n₂) → ZMod 2) :=
  ((⊤ : Submodule (ZMod 2) (Fin n₁ → ZMod 2)).prod (⊥ : Submodule (ZMod 2) (Fin n₂ → ZMod 2)))
    |>.comap ((LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) finSumFinEquiv).trans
      (LinearEquiv.sumArrowLequivProdArrow (Fin n₁) (Fin n₂) (ZMod 2) (ZMod 2))).toLinearMap

@[simp]
theorem mem_finLeftSubmodule_iff {n₁ n₂ : ℕ} (v : Fin (n₁ + n₂) → ZMod 2) :
    v ∈ finLeftSubmodule n₁ n₂ ↔ ∀ j : Fin n₂, v (finSumFinEquiv (Sum.inr j)) = 0 := by
  simp only [finLeftSubmodule, Submodule.mem_comap, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
    LinearEquiv.funCongrLeft_apply, Submodule.mem_prod, Submodule.mem_top, Submodule.mem_bot,
    true_and]
  exact ⟨fun h j ↦ congrFun h j, fun h ↦ funext h⟩

private lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_eq_one_of_ne_zero {z : ZMod 2} (hz : z ≠ 0) : z = 1 :=
  (zmod2_eq_zero_or_one z).resolve_left hz

private lemma add_self_eq_zero_of_algebra_zmod2 {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (x : K) : x + x = 0 := by
  have h2 : (2 : K) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 2) K) 2, show (2 : ZMod 2) = 0 by decide, map_zero]
  rw [← two_mul, h2, zero_mul]

private def b2k {K : Type*} [Field K] (b : Bool) : K := if b then 1 else 0

private lemma b2k_xor {K : Type*} [Field K] [Algebra (ZMod 2) K] (a b : Bool) :
    (b2k (a ^^ b) : K) = b2k a + b2k b := by
  cases a <;> cases b <;> simp [b2k, add_self_eq_zero_of_algebra_zmod2]

private lemma zmod2_toBool_mul {K : Type*} [Field K] [Algebra (ZMod 2) K] (z : ZMod 2) (t : K) :
    t * algebraMap (ZMod 2) K z = b2k (decide (z = 1)) * t := by
  rcases zmod2_eq_zero_or_one z with rfl | rfl <;> simp [b2k]

private lemma zmod2_poly_irreducible_of_no_small_dvd {f : Polynomial (ZMod 2)}
    (hmon : f.Monic) (hdeg : 2 ≤ f.natDegree)
    (he0 : f.eval 0 = 1) (he1 : f.eval 1 = 1)
    (hno : ∀ g : Polynomial (ZMod 2), g ∣ f → 2 ≤ g.natDegree → 2 * g.natDegree ≤ f.natDegree →
      g.eval 0 ≠ 0 → g.eval 1 ≠ 0 → False) :
    Irreducible f := by
  have hne : f ≠ 0 := hmon.ne_zero
  have hnoroot : ∀ r : ZMod 2, f.eval r ≠ 0 := fun r ↦ by
    rcases zmod2_eq_zero_or_one r with rfl | rfl <;> simp [he0, he1]
  have hunit : ∀ p : Polynomial (ZMod 2), IsUnit p ↔ p.natDegree = 0 ∧ p ≠ 0 := fun p ↦ by
    rw [Polynomial.isUnit_iff]
    refine ⟨fun ⟨r, hr, h⟩ ↦
      ⟨h ▸ Polynomial.natDegree_C r, h ▸ Polynomial.C_ne_zero.mpr hr.ne_zero⟩,
      fun ⟨hd, hp⟩ ↦ ⟨p.coeff 0, isUnit_iff_ne_zero.mpr fun h0 ↦ hp
        (by rw [Polynomial.eq_C_of_natDegree_eq_zero hd, h0, map_zero]),
        (Polynomial.eq_C_of_natDegree_eq_zero hd).symm⟩⟩
  refine ⟨fun hu ↦ by rw [hunit] at hu; omega, fun a b hab ↦ ?_⟩
  have ha0 : a ≠ 0 := fun h ↦ hne (by rw [hab, h, zero_mul])
  have hb0 : b ≠ 0 := fun h ↦ hne (by rw [hab, h, mul_zero])
  have hsum : a.natDegree + b.natDegree = f.natDegree := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab]
  by_contra hnot; push Not at hnot
  have ha_pos : 0 < a.natDegree := by
    by_contra h; exact hnot.1 ((hunit a).mpr ⟨by omega, ha0⟩)
  have hb_pos : 0 < b.natDegree := by
    by_contra h; exact hnot.2 ((hunit b).mpr ⟨by omega, hb0⟩)
  have hsmall :
      ∃ g : Polynomial (ZMod 2), g ∣ f ∧ 1 ≤ g.natDegree ∧ 2 * g.natDegree ≤ f.natDegree :=
    if h : 2 * a.natDegree ≤ f.natDegree then ⟨a, ⟨b, hab⟩, by omega, h⟩
    else ⟨b, ⟨a, by rw [mul_comm, ← hab]⟩, by omega, by omega⟩
  rcases hsmall with ⟨g, ⟨q, hfq⟩, hg1, hg2⟩
  have hgeval : ∀ r : ZMod 2, g.eval r ≠ 0 := fun r hr ↦
    hnoroot r (by rw [hfq, Polynomial.eval_mul, hr, zero_mul])
  by_cases hd1 : g.natDegree = 1
  · have hg0 : g ≠ 0 := fun h ↦ by rw [h] at hd1; simp at hd1
    have hgeq : g = Polynomial.C (g.coeff 0) + Polynomial.C (g.coeff 1) * Polynomial.X := by
      ext n; match n with
      | 0 => simp
      | 1 => simp
      | n + 2 => simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < n + 2)]
    have hc1 : g.coeff 1 = 1 := zmod2_eq_one_of_ne_zero (by
      have := Polynomial.leadingCoeff_ne_zero.mpr hg0; rwa [Polynomial.leadingCoeff, hd1] at this)
    have hc0 : g.coeff 0 = 1 := zmod2_eq_one_of_ne_zero (by
      have h0 := hgeval 0; rw [hgeq] at h0; simpa using h0)
    have h1 := hgeval 1
    rw [hgeq, hc0, hc1] at h1
    simp only [map_one, one_mul, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X] at h1
    exact h1 (by decide)
  · exact hno g ⟨q, hfq⟩ (by omega) hg2 (hgeval 0) (hgeval 1)

private lemma zmod2_not_dvd_of_rem {f g q r : Polynomial (ZMod 2)} (hdvd : g ∣ f)
    (hrem : f = q * g + r) (hr0 : r ≠ 0) (hlt : r.natDegree < g.natDegree) : False := by
  rcases hdvd with ⟨k, hfk⟩
  have hgr : g ∣ r := ⟨k - q, by
    have : g * k = q * g + r := hfk.symm.trans hrem
    linear_combination -this⟩
  have := Polynomial.natDegree_le_of_dvd hgr hr0; omega

private lemma isIClub_map_linearEquiv {F K V W : Type*} [Field F] [Field K] [Algebra F K]
    [AddCommGroup V] [Module F V] [Module K V] [IsScalarTower F K V]
    [AddCommGroup W] [Module F W] [Module K W] [IsScalarTower F K W]
    (e : V ≃ₗ[K] W) {i n : ℕ} (S : Submodule F V) :
    IsIClub K i n (S.map (e.restrictScalars F).toLinearMap) ↔ IsIClub K i n S := by
  let φ : ℙ K V ≃ ℙ K W := Projectivization.mapEquiv e
  have hlin := Projectivization.linearSet_map_linearEquiv e S
  have hwt := Projectivization.linearSetWeight_map_linearEquiv e S
  have hdim := LinearEquiv.finrank_map_eq (e.restrictScalars F) S
  rw [isIClub_def, isIClub_def]
  constructor
  · rintro ⟨hd, P₀, hP₀, hP₀_wt, hother⟩
    rw [← hlin] at hP₀; rcases hP₀ with ⟨Q₀, hQ₀, rfl⟩
    refine ⟨hdim ▸ hd, Q₀, hQ₀, by rwa [← hwt Q₀], fun Q hQ hne ↦ ?_⟩
    rw [← hwt Q]; exact hother (φ Q) (hlin ▸ ⟨Q, hQ, rfl⟩) (fun h ↦ hne (φ.injective h))
  · rintro ⟨hd, Q₀, hQ₀, hQ₀_wt, hother⟩
    refine ⟨by rw [hdim, hd], φ Q₀, hlin ▸ ⟨Q₀, hQ₀, rfl⟩, by rwa [hwt Q₀], fun P hP hne ↦ ?_⟩
    rw [← hlin] at hP; rcases hP with ⟨Q, hQ, rfl⟩
    rw [hwt Q]; exact hother Q hQ (fun h ↦ hne (congrArg φ h))

private lemma isIClub_matrixSystem_map_algHom {F L K : Type*} [Field F] [Field L] [Field K]
    [Algebra F L] [Algebra F K] {n i r : ℕ} (σ : L →ₐ[F] K)
    (G : Matrix (Fin 2) (Fin n) L) (h : IsIClub L i r (matrixSystem F G)) :
    IsIClub K i r (matrixSystem F (G.map σ)) := by
  let φ : (Fin 2 → L) →ₗ[F] (Fin 2 → K) :=
    { toFun := fun v j ↦ σ (v j)
      map_add' := fun u v ↦ funext fun j ↦ map_add σ (u j) (v j)
      map_smul' := fun c v ↦ funext fun j ↦ by simp [Algebra.smul_def, map_mul, AlgHom.commutes] }
  have hφ_inj : Function.Injective φ := fun _ _ h ↦ funext fun j ↦ σ.injective (congrFun h j)
  have hφ_comm : ∀ x : Fin n → F,
      φ (QMatroid.matrixToLinearMap F G x) = QMatroid.matrixToLinearMap F (G.map σ) x := fun x ↦ by
    ext j; simp [φ, QMatroid.matrixToLinearMap_apply, Matrix.mulVec, dotProduct, AlgHom.commutes]
  have hmap : (matrixSystem F G).map φ = matrixSystem F (G.map σ) := by
    ext y; simp only [Submodule.mem_map, mem_matrixSystem_iff]
    exact ⟨fun ⟨_, ⟨x, rfl⟩, h⟩ ↦ ⟨x, (hφ_comm x).symm.trans h⟩,
      fun ⟨x, h⟩ ↦ ⟨QMatroid.matrixToLinearMap F G x, ⟨x, rfl⟩, (hφ_comm x).trans h⟩⟩
  have hφ_ne : ∀ {u : Fin 2 → L}, u ≠ 0 → φ u ≠ 0 := fun hu h0 ↦
    hu (hφ_inj (h0.trans (map_zero φ).symm))
  have hscale : ∀ {u v : Fin 2 → L} (hu : u ≠ 0) (c : K), c • φ u = φ v →
      ∃ a : L, σ a = c ∧ a • u = v := fun {u v} hu c hc ↦ by
    have hex : ∃ j : Fin 2, u j ≠ 0 := by by_contra hall; push Not at hall; exact hu (funext hall)
    rcases hex with ⟨j, hj⟩
    have hσu : σ (u j) ≠ 0 := fun h0 ↦ hj (σ.injective (h0.trans (map_zero σ).symm))
    have hc_eq : c = σ (v j * (u j)⁻¹) := by
      have hcj : c * σ (u j) = σ (v j) := congrFun hc j
      rw [map_mul, map_inv₀, ← hcj, mul_inv_cancel_right₀ hσu]
    refine ⟨v j * (u j)⁻¹, hc_eq.symm, funext fun t ↦ σ.injective ?_⟩
    have hct : c * σ (u t) = σ (v t) := congrFun hc t
    change σ ((v j * (u j)⁻¹) * u t) = σ (v t); rw [map_mul, ← hc_eq, hct]
  have hwt_eq : ∀ {u : Fin 2 → L} (hu : u ≠ 0),
      Projectivization.linearSetWeight K (matrixSystem F (G.map σ))
          (Projectivization.mk K (φ u) (hφ_ne hu)) =
        Projectivization.linearSetWeight L (matrixSystem F G) (Projectivization.mk L u hu) := by
    intro u hu
    rw [Projectivization.linearSetWeight_mk, Projectivization.linearSetWeight_mk]
    have hsub : (((L ∙ u).restrictScalars F) ⊓ matrixSystem F G).map φ =
        ((K ∙ φ u).restrictScalars F) ⊓ matrixSystem F (G.map σ) := by
      ext y; simp only [Submodule.mem_map, Submodule.mem_inf, Submodule.restrictScalars_mem,
        Submodule.mem_span_singleton]
      constructor
      · rintro ⟨w, ⟨⟨a, rfl⟩, hwS⟩, rfl⟩
        exact ⟨⟨σ a, funext fun j ↦ by simp [φ, map_mul]⟩, hmap ▸ ⟨a • u, hwS, rfl⟩⟩
      · rintro ⟨⟨c, hc⟩, hyS⟩
        rw [← hmap] at hyS; rcases hyS with ⟨w, hwS, rfl⟩
        rcases hscale hu c hc with ⟨a, _, haw⟩
        exact ⟨w, ⟨⟨a, haw⟩, hwS⟩, rfl⟩
    rw [← hsub]; exact (Submodule.equivMapOfInjective φ hφ_inj _).finrank_eq.symm
  rw [isIClub_def] at h ⊢
  rcases h with ⟨hdim, P₀, hP₀_mem, hP₀_wt, hother⟩
  rcases (Projectivization.mem_linearSet_iff).mp hP₀_mem with ⟨u₀, hu₀S, hu₀0, rfl⟩
  refine ⟨by rw [← hmap, (Submodule.equivMapOfInjective φ hφ_inj _).finrank_eq.symm, hdim],
    Projectivization.mk K (φ u₀) (hφ_ne hu₀0),
    (Projectivization.mem_linearSet_iff).mpr ⟨φ u₀, hmap ▸ ⟨u₀, hu₀S, rfl⟩, hφ_ne hu₀0, rfl⟩,
    by rw [hwt_eq hu₀0, hP₀_wt], fun Q hQ hne ↦ ?_⟩
  rcases (Projectivization.mem_linearSet_iff).mp hQ with ⟨y, hyS, hy0, rfl⟩
  rw [← hmap] at hyS; rcases hyS with ⟨u, huS, rfl⟩
  have hu0 : u ≠ 0 := fun h0 ↦ hy0 (by rw [h0, map_zero])
  rw [show Projectivization.mk K (φ u) hy0 = Projectivization.mk K (φ u) (hφ_ne hu0) from rfl,
    hwt_eq hu0]
  refine hother (Projectivization.mk L u hu0)
    ((Projectivization.mem_linearSet_iff).mpr ⟨u, huS, hu0, rfl⟩) fun heq ↦ hne ?_
  rw [Projectivization.mk_eq_mk_iff] at heq ⊢
  rcases heq with ⟨a, ha⟩
  have ha0 : σ (a : L) ≠ 0 := fun h0 ↦ a.ne_zero (σ.injective (h0.trans (map_zero σ).symm))
  refine ⟨Units.mk0 (σ a) ha0, funext fun t ↦ ?_⟩
  have hat : (a : L) * u₀ t = u t := congrFun ha t
  simpa [φ, map_mul] using congrArg σ hat

private lemma qSystem_rank_one_uniform_of_injective {K : Type*} [Field K] [Algebra (ZMod 2) K]
    [FiniteDimensional (ZMod 2) K] {n : ℕ} (G : Matrix (Fin 1) (Fin n) K)
    (hG : Function.Injective (QMatroid.matrixToLinearMap (ZMod 2) G)) :
    (qSystemQMatroid K (matrixSystem (ZMod 2) G)).IsEquiv
      (QMatroid.uniform (ZMod 2) (Fin n → ZMod 2) 1) := by
  refine (ofMatrix_isEquiv_qSystem G hG).symm.trans ?_
  have heq : QMatroid.ofMatrix (ZMod 2) G = QMatroid.uniform (ZMod 2) (Fin n → ZMod 2) 1 := by
    apply QMatroid.ext_rk; intro V; rw [QMatroid.uniform_rk_apply]
    by_cases hV : V = ⊥
    · subst hV; rw [QMatroid.rk_bot, finrank_bot, min_zero]
    · obtain ⟨v, hvV, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
      have hdim_pos : 1 ≤ Module.finrank (ZMod 2) V :=
        (finrank_span_singleton (K := ZMod 2) hv0).symm.le.trans
          (Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr hvV))
      have hle1 : (QMatroid.ofMatrix (ZMod 2) G).rk V ≤ 1 := by
        rw [QMatroid.ofMatrix_rk_apply]
        simpa [Module.finrank_fin_fun] using Submodule.finrank_le
          (Submodule.span K (QMatroid.matrixToLinearMap (ZMod 2) G '' (V : Set (Fin n → ZMod 2))))
      have hgv : QMatroid.matrixToLinearMap (ZMod 2) G v ≠ 0 := fun h0 ↦
        hv0 (hG (h0.trans (map_zero _).symm))
      have hge1 : 1 ≤ (QMatroid.ofMatrix (ZMod 2) G).rk V := by
        rw [QMatroid.ofMatrix_rk_apply]
        exact (finrank_span_singleton (K := K) hgv).symm.le.trans (Submodule.finrank_mono
          ((Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.subset_span ⟨v, hvV, rfl⟩)))
      omega
  rw [heq]; exact ⟨QMatroid.Equiv.refl _⟩

private lemma blockMatrix_represents_and_isIClub_iff {K : Type*} [Field K] [Algebra (ZMod 2) K]
    [FiniteDimensional (ZMod 2) K] {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁)
    (G₁ : Matrix (Fin 1) (Fin n₁) K) (G₂ : Matrix (Fin 1) (Fin n₂) K)
    (X : Matrix (Fin 1) (Fin n₂) K)
    (hG₁ : Function.Injective (QMatroid.matrixToLinearMap (ZMod 2) G₁))
    (hG₂ : Function.Injective (QMatroid.matrixToLinearMap (ZMod 2) G₂)) :
    let G : Matrix (Fin 2) (Fin (n₁ + n₂)) K :=
      (Matrix.fromBlocks G₁ X 0 G₂).reindex finSumFinEquiv finSumFinEquiv
    ((QMatroid.ofMatrix (ZMod 2) G).IsEquiv
        (freeProduct (QMatroid.uniform (ZMod 2) (Fin n₁ → ZMod 2) 1)
          (QMatroid.uniform (ZMod 2) (Fin n₂ → ZMod 2) 1)) ↔
      IsIClub K n₁ (n₁ + n₂) (matrixSystem (ZMod 2) G)) ∧
    (IsIClub K n₁ (n₁ + n₂) (matrixSystem (ZMod 2) G) ↔
      ∀ (a b : Fin n₁ → ZMod 2) (c d : Fin n₂ → ZMod 2), c ≠ 0 → d ≠ 0 →
        (QMatroid.matrixToLinearMap (ZMod 2) G₁ a 0 +
          QMatroid.matrixToLinearMap (ZMod 2) X c 0) *
          QMatroid.matrixToLinearMap (ZMod 2) G₂ d 0 =
        (QMatroid.matrixToLinearMap (ZMod 2) G₁ b 0 +
          QMatroid.matrixToLinearMap (ZMod 2) X d 0) *
          QMatroid.matrixToLinearMap (ZMod 2) G₂ c 0 →
        a = b ∧ c = d) := by
  intro G
  let Gblk : Matrix (Fin 1 ⊕ Fin 1) (Fin n₁ ⊕ Fin n₂) K := Matrix.fromBlocks G₁ X 0 G₂
  let S₁ := matrixSystem (ZMod 2) G₁; let S₂ := matrixSystem (ZMod 2) G₂
  let σ := sigmaOfMatrix G₂ hG₂ X; let S := systemFreeProduct S₁ S₂ σ
  have hU₁ := qSystem_rank_one_uniform_of_injective G₁ hG₁
  have hU₂ := qSystem_rank_one_uniform_of_injective G₂ hG₂
  have hS₁_dim : Module.finrank (ZMod 2) S₁ = n₁ := by
    simpa [Module.finrank_fin_fun] using hU₁.finrank_eq
  have hS₂_dim : Module.finrank (ZMod 2) S₂ = n₂ := by
    simpa [Module.finrank_fin_fun] using hU₂.finrank_eq
  have hG_equiv_S : (QMatroid.ofMatrix (ZMod 2) G).IsEquiv (qSystemQMatroid K S) :=
    (QMatroid.ofMatrix_reindex_isEquiv (F := ZMod 2) Gblk finSumFinEquiv finSumFinEquiv).trans
      (ofMatrix_fromBlocks_isEquiv_systemFreeProduct G₁ G₂ hG₁ hG₂ X)
  let eRow : (Fin 2 → K) ≃ₗ[K] ((Fin 1 → K) × (Fin 1 → K)) :=
    (LinearEquiv.funCongrLeft K K finSumFinEquiv).trans
      (LinearEquiv.sumArrowLequivProdArrow (Fin 1) (Fin 1) K K)
  have hsys_map :
      (matrixSystem (ZMod 2) G).map (eRow.restrictScalars (ZMod 2)).toLinearMap = S := by
    have hreidx : (matrixSystem (ZMod 2) G).map
        ((LinearEquiv.funCongrLeft K K finSumFinEquiv).restrictScalars (ZMod 2)).toLinearMap =
        matrixSystem (ZMod 2) Gblk := by
      ext y; simp only [Submodule.mem_map, mem_matrixSystem_iff]
      constructor
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        refine ⟨x ∘ finSumFinEquiv, funext fun i ↦ ?_⟩
        change ∑ j, Gblk i j * algebraMap (ZMod 2) K (x (finSumFinEquiv j)) =
          ∑ k, G (finSumFinEquiv i) k * algebraMap (ZMod 2) K (x k)
        rw [← Equiv.sum_comp finSumFinEquiv]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [G, Gblk, Matrix.reindex_apply]
      · rintro ⟨x, rfl⟩
        refine ⟨QMatroid.matrixToLinearMap (ZMod 2) G (x ∘ finSumFinEquiv.symm),
          ⟨x ∘ finSumFinEquiv.symm, rfl⟩, funext fun i ↦ ?_⟩
        change ∑ k, G (finSumFinEquiv i) k * algebraMap (ZMod 2) K (x (finSumFinEquiv.symm k)) =
          ∑ j, Gblk i j * algebraMap (ZMod 2) K (x j)
        rw [← Equiv.sum_comp finSumFinEquiv]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [G, Gblk, Matrix.reindex_apply]
    have hcomp : (matrixSystem (ZMod 2) G).map (eRow.restrictScalars (ZMod 2)).toLinearMap =
        ((matrixSystem (ZMod 2) G).map
          ((LinearEquiv.funCongrLeft K K finSumFinEquiv).restrictScalars (ZMod 2)).toLinearMap).map
          ((LinearEquiv.sumArrowLequivProdArrow (Fin 1) (Fin 1) K K).restrictScalars
            (ZMod 2)).toLinearMap := by rw [← Submodule.map_comp]; rfl
    rw [hcomp, hreidx]; exact matrixSystem_fromBlocks_map_eq_systemFreeProduct G₁ G₂ hG₂ X
  have hclub_iff : IsIClub K n₁ (n₁ + n₂) (matrixSystem (ZMod 2) G) ↔ IsIClub K n₁ (n₁ + n₂) S := by
    rw [← hsys_map, isIClub_map_linearEquiv eRow]
  have hrep_S : (qSystemQMatroid K S).IsEquiv
      (freeProduct (QMatroid.uniform (ZMod 2) (Fin n₁ → ZMod 2) 1)
        (QMatroid.uniform (ZMod 2) (Fin n₂ → ZMod 2) 1)) ↔
      IsIClub K n₁ (n₁ + n₂) S :=
    systemFreeProduct_represents_uniform_one_iff_isIClub (by simp) (by simp) hn₁ hU₁ hU₂ σ
  refine ⟨by rw [hclub_iff, ← hrep_S]; exact ⟨hG_equiv_S.symm.trans, hG_equiv_S.trans⟩, ?_⟩
  have hcol_S : IsIClub K n₁ (n₁ + n₂) S ↔ ∀ u ∈ S, ∀ v ∈ S, u.2 ≠ 0 → v.2 ≠ 0 →
      (∃ c : K, c • u = v) → ∃ c : ZMod 2, c • u = v :=
    isIClub_systemFreeProduct_iff_collinear (by simp) hn₁ S₁ hS₁_dim S₂ hS₂_dim σ
  rw [hclub_iff, hcol_S]
  have hmemS : ∀ p : (Fin 1 → K) × (Fin 1 → K), p ∈ S ↔
      ∃ (a : Fin n₁ → ZMod 2) (c : Fin n₂ → ZMod 2),
        QMatroid.matrixToLinearMap (ZMod 2) G₁ a + QMatroid.matrixToLinearMap (ZMod 2) X c = p.1 ∧
        QMatroid.matrixToLinearMap (ZMod 2) G₂ c = p.2 := fun p ↦ by
    rw [mem_systemFreeProduct_iff]; constructor
    · rintro ⟨⟨u, hu⟩, ⟨w, hw⟩, h1, h2⟩
      rcases (mem_matrixSystem_iff G₁ u).mp hu with ⟨a, rfl⟩
      rcases (mem_matrixSystem_iff G₂ w).mp hw with ⟨c, rfl⟩
      have hw_eq : (⟨QMatroid.matrixToLinearMap (ZMod 2) G₂ c, hw⟩ : matrixSystem (ZMod 2) G₂) =
          matrixSystemMap (ZMod 2) G₂ c := Subtype.ext (matrixSystemMap_apply G₂ c).symm
      have hσc : σ ⟨QMatroid.matrixToLinearMap (ZMod 2) G₂ c, hw⟩ =
          QMatroid.matrixToLinearMap (ZMod 2) X c := by
        dsimp only [σ]; rw [hw_eq, sigmaOfMatrix_apply]
      exact ⟨a, c, by rwa [hσc] at h1, h2⟩
    · rintro ⟨a, c, h1, h2⟩
      refine ⟨matrixSystemMap (ZMod 2) G₁ a, matrixSystemMap (ZMod 2) G₂ c,
        by dsimp only [σ]; rw [matrixSystemMap_apply, sigmaOfMatrix_apply]; exact h1,
        by rw [matrixSystemMap_apply]; exact h2⟩
  constructor
  · intro hcol a b c d hc hd heq
    set u : (Fin 1 → K) × (Fin 1 → K) :=
      (QMatroid.matrixToLinearMap (ZMod 2) G₁ a + QMatroid.matrixToLinearMap (ZMod 2) X c,
       QMatroid.matrixToLinearMap (ZMod 2) G₂ c)
    set v : (Fin 1 → K) × (Fin 1 → K) :=
      (QMatroid.matrixToLinearMap (ZMod 2) G₁ b + QMatroid.matrixToLinearMap (ZMod 2) X d,
       QMatroid.matrixToLinearMap (ZMod 2) G₂ d)
    have hu2 : u.2 ≠ 0 := fun h0 ↦ hc (hG₂ (h0.trans (map_zero _).symm))
    have hv2 : v.2 ≠ 0 := fun h0 ↦ hd (hG₂ (h0.trans (map_zero _).symm))
    have hu20 : u.2 0 ≠ 0 := fun h0 ↦ hu2 (funext fun i ↦ by rw [Fin.eq_zero i]; exact h0)
    have hKcol : ∃ k : K, k • u = v := by
      refine ⟨v.2 0 * (u.2 0)⁻¹, Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)⟩
      · rw [Fin.eq_zero i]; change (v.2 0 * (u.2 0)⁻¹) * u.1 0 = v.1 0
        have hcross : u.1 0 * v.2 0 = v.1 0 * u.2 0 := heq
        rw [show v.2 0 * (u.2 0)⁻¹ * u.1 0 = u.1 0 * v.2 0 * (u.2 0)⁻¹ by ring,
          hcross, mul_inv_cancel_right₀ hu20]
      · rw [Fin.eq_zero i]; change (v.2 0 * (u.2 0)⁻¹) * u.2 0 = v.2 0
        rw [inv_mul_cancel_right₀ hu20]
    rcases hcol u ((hmemS u).mpr ⟨a, c, rfl, rfl⟩) v ((hmemS v).mpr ⟨b, d, rfl, rfl⟩)
        hu2 hv2 hKcol with ⟨k, hk⟩
    rcases zmod2_eq_zero_or_one k with rfl | rfl
    · rw [zero_smul] at hk; exact absurd (by rw [← hk]; rfl) hv2
    · rw [one_smul] at hk
      have hcd : c = d := hG₂ (congrArg Prod.snd hk)
      subst hcd; exact ⟨hG₁ (add_right_cancel (congrArg Prod.fst hk)), rfl⟩
  · intro hdet u huS v hvS hu2 hv2 ⟨k, hkuv⟩
    rcases (hmemS u).mp huS with ⟨a, c, hu1, hu2_eq⟩
    rcases (hmemS v).mp hvS with ⟨b, d, hv1, hv2_eq⟩
    have hc : c ≠ 0 := fun h0 ↦ hu2 (by rw [← hu2_eq, h0, map_zero])
    have hd : d ≠ 0 := fun h0 ↦ hv2 (by rw [← hv2_eq, h0, map_zero])
    have hcross : u.1 0 * v.2 0 = v.1 0 * u.2 0 := by
      have h1 : k * u.1 0 = v.1 0 := congrFun (congrArg Prod.fst hkuv) 0
      have h2 : k * u.2 0 = v.2 0 := congrFun (congrArg Prod.snd hkuv) 0
      rw [← h1, ← h2]; ring
    rw [← hu1, ← hu2_eq, ← hv1, ← hv2_eq] at hcross
    rcases hdet a b c d hc hd hcross with ⟨rfl, rfl⟩
    exact ⟨1, by rw [one_smul]; exact Prod.ext (hu1.symm.trans hv1) (hu2_eq.symm.trans hv2_eq)⟩

private lemma ofMatrix_block_isCyclicFlat_iff {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {n₁ n₂ : ℕ} (hn₁ : 1 < n₁) (hn₂ : 1 < n₂)
    (G₁ : Matrix (Fin 1) (Fin n₁) K) (G₂ : Matrix (Fin 1) (Fin n₂) K)
    (X : Matrix (Fin 1) (Fin n₂) K)
    (hG₁ : Function.Injective (QMatroid.matrixToLinearMap (ZMod 2) G₁))
    (hrep : (QMatroid.ofMatrix (ZMod 2)
        ((Matrix.fromBlocks G₁ X 0 G₂).reindex finSumFinEquiv finSumFinEquiv)).IsEquiv
      (freeProduct (QMatroid.uniform (ZMod 2) (Fin n₁ → ZMod 2) 1)
        (QMatroid.uniform (ZMod 2) (Fin n₂ → ZMod 2) 1))) :
    let G : Matrix (Fin 2) (Fin (n₁ + n₂)) K :=
      (Matrix.fromBlocks G₁ X 0 G₂).reindex finSumFinEquiv finSumFinEquiv
    (∀ Z : Submodule (ZMod 2) (Fin (n₁ + n₂) → ZMod 2),
      (QMatroid.ofMatrix (ZMod 2) G).IsCyclicFlat Z ↔
        Z = ⊥ ∨ Z = finLeftSubmodule n₁ n₂ ∨ Z = ⊤) ∧
    (QMatroid.ofMatrix (ZMod 2) G).rk (finLeftSubmodule n₁ n₂) = 1 ∧
    (QMatroid.ofMatrix (ZMod 2) G).rank = 2 := by
  intro G
  set M := QMatroid.ofMatrix (ZMod 2) G
  have hM_rank : M.rank = 2 := hrep.rank_eq.trans (by
    rw [freeProduct_rank, QMatroid.rank_def, QMatroid.rank_def, QMatroid.uniform_rk_apply,
      QMatroid.uniform_rk_apply, finrank_top, finrank_top, Module.finrank_fin_fun,
      Module.finrank_fin_fun]; omega)
  rcases (isEquiv_freeProduct_uniform_iff_cyclicFlats (k₁ := 1) (k₂ := 1)
    (by decide) (by rw [Module.finrank_fin_fun]; exact hn₁)
    (by decide) (by rw [Module.finrank_fin_fun]; exact hn₂) M (by simp) hM_rank).mp hrep with
    ⟨W, hW_dim, hW_cf, hW_rk⟩
  set L := finLeftSubmodule n₁ n₂
  have hL_dim : Module.finrank (ZMod 2) L = n₁ := by
    let e := (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) finSumFinEquiv).trans
      (LinearEquiv.sumArrowLequivProdArrow (Fin n₁) (Fin n₂) (ZMod 2) (ZMod 2))
    have hLmap : L.map e.toLinearMap =
        LinearMap.range (LinearMap.inl (ZMod 2) (Fin n₁ → ZMod 2) (Fin n₂ → ZMod 2)) := by
      rw [show L.map e.toLinearMap = (⊤ : Submodule (ZMod 2) _).prod ⊥ from
        Submodule.map_comap_eq_of_surjective e.surjective _]
      ext ⟨x, y⟩; simp [eq_comm]
    rw [← LinearEquiv.finrank_map_eq e L, hLmap,
      LinearMap.finrank_range_of_inj LinearMap.inl_injective, Module.finrank_fin_fun]
  have hL_rk : M.rk L = 1 := by
    have hle1 : M.rk L ≤ 1 := by
      rw [QMatroid.ofMatrix_rk_apply]
      let e0 : Fin 2 → K := ![1, 0]
      have hsub : Submodule.span K (QMatroid.matrixToLinearMap (ZMod 2) G '' (L : Set _)) ≤
          (K ∙ e0) := Submodule.span_le.mpr fun _ ⟨v, hvL, hvEq⟩ ↦ by
        subst hvEq
        have hv1 : QMatroid.matrixToLinearMap (ZMod 2) G v 1 = 0 := by
          rw [QMatroid.matrixToLinearMap_apply]
          change ∑ k, G 1 k * algebraMap (ZMod 2) K (v k) = 0
          rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
          have h1 : (∑ i : Fin n₁, G 1 (finSumFinEquiv (Sum.inl i)) *
              algebraMap (ZMod 2) K (v (finSumFinEquiv (Sum.inl i)))) = 0 :=
            Finset.sum_eq_zero fun i _ ↦ by
              have hidx : finSumFinEquiv.symm (1 : Fin (1 + 1)) = Sum.inr (0 : Fin 1) := by decide
              have h0 : G 1 (finSumFinEquiv (Sum.inl i)) = 0 := by
                change Matrix.fromBlocks G₁ X 0 G₂ (finSumFinEquiv.symm (1 : Fin (1 + 1)))
                  (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i))) = 0
                rw [hidx, Equiv.symm_apply_apply]; rfl
              rw [h0, zero_mul]
          have h2 : (∑ j : Fin n₂, G 1 (finSumFinEquiv (Sum.inr j)) *
              algebraMap (ZMod 2) K (v (finSumFinEquiv (Sum.inr j)))) = 0 :=
            Finset.sum_eq_zero fun j _ ↦ by
              rw [(mem_finLeftSubmodule_iff v).mp hvL j, map_zero, mul_zero]
          rw [h1, h2, add_zero]
        exact Submodule.mem_span_singleton.mpr ⟨QMatroid.matrixToLinearMap (ZMod 2) G v 0,
          funext fun i ↦ by fin_cases i <;> [simp [e0]; simpa [e0] using hv1.symm]⟩
      have hne0 : e0 ≠ 0 :=
        fun h0 ↦ one_ne_zero (α := K) (by simpa [e0] using congrFun h0 (0 : Fin 2))
      exact (Submodule.finrank_mono hsub).trans (by rw [finrank_span_singleton hne0])
    have hge1 : 1 ≤ M.rk L := by
      let v₀ : Fin (n₁ + n₂) → ZMod 2 := Pi.single (finSumFinEquiv (Sum.inl ⟨0, by omega⟩)) 1
      have hv₀L : v₀ ∈ L := (mem_finLeftSubmodule_iff v₀).mpr fun j ↦
        Pi.single_eq_of_ne (M := fun _ ↦ ZMod 2)
          (fun h ↦ Sum.inr_ne_inl (finSumFinEquiv.injective h)) 1
      have hv₀_img : QMatroid.matrixToLinearMap (ZMod 2) G v₀ ≠ 0 := fun h0 ↦ by
        have h00 := congrFun h0 0
        have hidx : finSumFinEquiv.symm (0 : Fin (1 + 1)) = Sum.inl (0 : Fin 1) := by decide
        have heval : QMatroid.matrixToLinearMap (ZMod 2) G v₀ 0 =
            QMatroid.matrixToLinearMap (ZMod 2) G₁ (Pi.single ⟨0, by omega⟩ 1) 0 := by
          rw [QMatroid.matrixToLinearMap_apply, QMatroid.matrixToLinearMap_apply]
          change ∑ k, G 0 k * algebraMap (ZMod 2) K (v₀ k) =
            ∑ i, G₁ 0 i * algebraMap (ZMod 2) K ((Pi.single ⟨0, by omega⟩ 1 : Fin n₁ → ZMod 2) i)
          rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
          have hr : (∑ j : Fin n₂, G 0 (finSumFinEquiv (Sum.inr j)) *
              algebraMap (ZMod 2) K (v₀ (finSumFinEquiv (Sum.inr j)))) = 0 :=
            Finset.sum_eq_zero fun j _ ↦ by
              rw [(mem_finLeftSubmodule_iff v₀).mp hv₀L j, map_zero, mul_zero]
          rw [hr, add_zero]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hG0i : G 0 (finSumFinEquiv (Sum.inl i)) = G₁ 0 i := by
            change Matrix.fromBlocks G₁ X 0 G₂ (finSumFinEquiv.symm (0 : Fin (1 + 1)))
              (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i))) = G₁ 0 i
            rw [hidx, Equiv.symm_apply_apply]; rfl
          rw [hG0i]; congr 2
          simp only [v₀, Pi.single_apply, EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq]
        rw [heval] at h00
        have hG1_zero : QMatroid.matrixToLinearMap (ZMod 2) G₁ (Pi.single ⟨0, by omega⟩ 1) = 0 :=
          funext fun i ↦ by rw [Fin.eq_zero i]; exact h00
        have hp0 : (Pi.single (⟨0, by omega⟩ : Fin n₁) (1 : ZMod 2) : Fin n₁ → ZMod 2) ≠ 0 :=
          fun h ↦ one_ne_zero (α := ZMod 2) (by simpa using congrFun h ⟨0, by omega⟩)
        exact hp0 (hG₁ (hG1_zero.trans (map_zero _).symm))
      rw [QMatroid.ofMatrix_rk_apply]
      exact (finrank_span_singleton (K := K) hv₀_img).symm.le.trans (Submodule.finrank_mono
        ((Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.subset_span ⟨v₀, hv₀L, rfl⟩)))
    omega
  have hLW : L = W := by
    obtain ⟨Z, hZcf, hZeq⟩ := M.exists_isCyclicFlat_rk_eq L
    rcases (hW_cf Z).mp hZcf with rfl | rfl | rfl
    · rw [QMatroid.rk_bot, zero_add, sup_bot_eq] at hZeq
      have hinj : Function.Injective (⊥ : Submodule (ZMod 2) (Fin (n₁ + n₂) → ZMod 2)).mkQ :=
        LinearMap.ker_eq_bot.mp (Submodule.ker_mkQ ⊥)
      rw [(Submodule.equivMapOfInjective _ hinj L).finrank_eq.symm, hL_dim, hL_rk] at hZeq; omega
    · rw [hL_rk, hW_rk] at hZeq
      have hmap_bot : (L ⊔ Z).map Z.mkQ = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
      have hLW_le : L ≤ Z := fun x hxL ↦ (Submodule.Quotient.mk_eq_zero Z).mp
        (by have hm : Z.mkQ x ∈ (L ⊔ Z).map Z.mkQ := ⟨x, Submodule.mem_sup_left hxL, rfl⟩
            rwa [hmap_bot, Submodule.mem_bot] at hm)
      exact Submodule.eq_of_le_of_finrank_eq hLW_le (by rw [hL_dim, hW_dim, Module.finrank_fin_fun])
    · rw [QMatroid.rk_top, hM_rank, hL_rk] at hZeq; omega
  subst hLW
  exact ⟨hW_cf, hL_rk, hM_rank⟩

end SharedHelpers

/-! ### 2. Example 5.17 (`ex:dependence_from_Gi`) over $\mathbb{F}_{2^4}$ -/

section Example517

/-- The primitive polynomial $X^4 + X + 1 \in \mathbb{F}_2[X]$ defining $\mathbb{F}_{2^4}$. -/
def f4 : Polynomial (ZMod 2) := Polynomial.X ^ 4 + Polynomial.X + 1

theorem f4_def : f4 = Polynomial.X ^ 4 + Polynomial.X + 1 := by rfl

theorem natDegree_f4 : f4.natDegree = 4 := by rw [f4_def]; compute_degree!

theorem monic_f4 : f4.Monic := by rw [f4_def]; monicity!

private lemma poly_deg2_zmod2_eq {g : Polynomial (ZMod 2)} (hd : g.natDegree = 2)
    (he0 : g.eval 0 ≠ 0) (he1 : g.eval 1 ≠ 0) :
    g = Polynomial.X ^ 2 + Polynomial.X + 1 := by
  have hg0 : g ≠ 0 := fun h ↦ by rw [h] at hd; simp at hd
  have hgeq : g = Polynomial.C (g.coeff 0) + Polynomial.C (g.coeff 1) * Polynomial.X +
      Polynomial.C (g.coeff 2) * Polynomial.X ^ 2 := by
    ext n; match n with
    | 0 => simp
    | 1 => simp
    | 2 => simp
    | n + 3 => simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < n + 3)]
  have hc2 : g.coeff 2 = 1 := zmod2_eq_one_of_ne_zero (by
    have := Polynomial.leadingCoeff_ne_zero.mpr hg0; rwa [Polynomial.leadingCoeff, hd] at this)
  have hc0 : g.coeff 0 = 1 := zmod2_eq_one_of_ne_zero (by rw [hgeq] at he0; simpa using he0)
  have hc1 : g.coeff 1 = 1 := by
    rcases zmod2_eq_zero_or_one (g.coeff 1) with h | h
    · rw [hgeq, hc0, hc2, h] at he1
      simp only [map_zero, zero_mul, add_zero, map_one, one_mul, Polynomial.eval_add,
        Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X] at he1
      exact absurd (by decide) he1
    · exact h
  rw [hgeq, hc0, hc1, hc2, map_one, one_mul, one_mul]; ring

/-- $X^4 + X + 1$ is irreducible over $\mathbb{F}_2$. -/
theorem irreducible_f4 : Irreducible f4 := by
  refine zmod2_poly_irreducible_of_no_small_dvd monic_f4 (by rw [natDegree_f4]; decide)
    (by simp [f4_def]) (by simp only [f4_def, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one]; decide) fun g hdvd hge hle he0 he1 ↦ ?_
  rw [natDegree_f4] at hle; have hg2 : g.natDegree = 2 := by omega
  have h2 : (2 : Polynomial (ZMod 2)) = 0 := by
    rw [← map_ofNat Polynomial.C 2, show (2 : ZMod 2) = 0 by decide, map_zero]
  refine zmod2_not_dvd_of_rem hdvd (q := Polynomial.X ^ 2 + Polynomial.X) (r := 1) ?_
    one_ne_zero (by rw [Polynomial.natDegree_one, hg2]; decide)
  rw [f4_def, poly_deg2_zmod2_eq hg2 he0 he1]
  linear_combination -(Polynomial.X ^ 3 + Polynomial.X ^ 2) * h2

/-- The concrete finite field $\mathbb{F}_{2^4} = \mathbb{F}_2[X]/(X^4 + X + 1)$. -/
def GF16 : Type := AdjoinRoot f4

instance instFieldGF16 : Field GF16 := by
  have : Fact (Irreducible f4) := ⟨irreducible_f4⟩
  exact inferInstanceAs (Field (AdjoinRoot f4))

instance instAlgebraZMod2GF16 : Algebra (ZMod 2) GF16 :=
  inferInstanceAs (Algebra (ZMod 2) (AdjoinRoot f4))

/-- The primitive root $\alpha \in \mathbb{F}_{2^4}$ satisfying $\alpha^4 = \alpha + 1$. -/
def α4 : GF16 := AdjoinRoot.root f4

theorem α4_pow_four : α4 ^ 4 = α4 + 1 := by
  have h0 : Polynomial.aeval α4 f4 = 0 := by
    change Polynomial.aeval (AdjoinRoot.root f4) f4 = 0
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  simp only [f4_def, map_add, map_pow, map_one, Polynomial.aeval_X] at h0
  linear_combination h0 - add_self_eq_zero_of_algebra_zmod2 (α4 + 1)

private def basisGF16 : Module.Basis (Fin 4) (ZMod 2) GF16 :=
  (AdjoinRoot.powerBasis monic_f4.ne_zero).basis.reindex
    (finCongr (by rw [AdjoinRoot.powerBasis_dim, natDegree_f4]))

private lemma basisGF16_apply (i : Fin 4) : basisGF16 i = α4 ^ (i : ℕ) := by
  change ((AdjoinRoot.powerBasis monic_f4.ne_zero).basis.reindex
      (finCongr (by rw [AdjoinRoot.powerBasis_dim, natDegree_f4]))) i =
    AdjoinRoot.root f4 ^ (i : ℕ)
  rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis_gen]
  rfl

theorem finrank_GF16 : Module.finrank (ZMod 2) GF16 = 4 := by
  rw [Module.finrank_eq_card_basis basisGF16, Fintype.card_fin]

instance instFiniteDimensionalZMod2GF16 : FiniteDimensional (ZMod 2) GF16 :=
  Module.finite_of_finrank_pos (by rw [finrank_GF16]; decide)

private def liftGF16 {K : Type*} [Field K] [Algebra (ZMod 2) K] (α : K) (hα : α ^ 4 = α + 1) :
    GF16 →ₐ[ZMod 2] K :=
  AdjoinRoot.liftAlgHom f4 (Algebra.ofId (ZMod 2) K) α (by
    rw [f4_def, Polynomial.eval₂_add, Polynomial.eval₂_add, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_one, hα]
    linear_combination add_self_eq_zero_of_algebra_zmod2 (α + 1))

private lemma liftGF16_α4 {K : Type*} [Field K] [Algebra (ZMod 2) K] (α : K)
    (hα : α ^ 4 = α + 1) : liftGF16 α hα α4 = α :=
  AdjoinRoot.liftAlgHom_root f4 (Algebra.ofId (ZMod 2) K) α _

private structure Vec4 where (b0 b1 b2 b3 : Bool) deriving DecidableEq
private def Vec4.zero : Vec4 := ⟨false, false, false, false⟩
private def Vec4.one : Vec4 := ⟨true, false, false, false⟩
private def Vec4.gen : Vec4 := ⟨false, true, false, false⟩
private def Vec4.add (u v : Vec4) : Vec4 := ⟨u.b0 ^^ v.b0, u.b1 ^^ v.b1, u.b2 ^^ v.b2, u.b3 ^^ v.b3⟩
private def Vec4.mulX (u : Vec4) : Vec4 := ⟨u.b3, u.b0 ^^ u.b3, u.b1, u.b2⟩
private def Vec4.mul (u v : Vec4) : Vec4 :=
  let s0 := if v.b0 then u else Vec4.zero
  let u1 := u.mulX; let s1 := if v.b1 then s0.add u1 else s0
  let u2 := u1.mulX; let s2 := if v.b2 then s1.add u2 else s1
  let u3 := u2.mulX; if v.b3 then s2.add u3 else s2
private def Vec4.pow (u : Vec4) : ℕ → Vec4 | 0 => Vec4.one | n + 1 => (u.pow n).mul u

private def eval4 (v : Vec4) : GF16 :=
  b2k v.b0 + b2k v.b1 * α4 + b2k v.b2 * α4 ^ 2 + b2k v.b3 * α4 ^ 3
private lemma eval4_zero : eval4 Vec4.zero = 0 := by simp [eval4, Vec4.zero, b2k]
private lemma eval4_one : eval4 Vec4.one = 1 := by simp [eval4, Vec4.one, b2k]
private lemma eval4_gen : eval4 Vec4.gen = α4 := by simp [eval4, Vec4.gen, b2k]
private lemma eval4_add (u v : Vec4) : eval4 (u.add v) = eval4 u + eval4 v := by
  simp only [eval4, Vec4.add, b2k_xor]; ring
private lemma eval4_mulX (u : Vec4) : eval4 u.mulX = eval4 u * α4 := by
  simp only [eval4, Vec4.mulX, b2k_xor]; linear_combination -(b2k u.b3 : GF16) * α4_pow_four
private lemma eval4_mul (u v : Vec4) : eval4 (u.mul v) = eval4 u * eval4 v := by
  have hite : ∀ b s w, eval4 (if b then Vec4.add s w else s) = eval4 s + b2k b * eval4 w :=
    fun b s w ↦ by cases b <;> simp [eval4_add, b2k]
  have hs0 : eval4 (if v.b0 then u else Vec4.zero) = b2k v.b0 * eval4 u := by
    cases v.b0 <;> simp [eval4_zero, b2k]
  simp only [Vec4.mul, hite, eval4_mulX, hs0]; simp only [eval4]; ring
private lemma eval4_pow (u : Vec4) (n : ℕ) : eval4 (u.pow n) = (eval4 u) ^ n := by
  induction n with
  | zero => simp [Vec4.pow, eval4_one]
  | succ n ih => rw [Vec4.pow, eval4_mul, ih, pow_succ]

private lemma eval4_injective : Function.Injective eval4 := by
  intro u v huv
  have hdiff : eval4 (u.add v) = 0 := by rw [eval4_add, huv, add_self_eq_zero_of_algebra_zmod2]
  let b2z : Bool → ZMod 2 := fun b ↦ if b then 1 else 0
  have hb2z : ∀ b, algebraMap (ZMod 2) GF16 (b2z b) = (b2k b : GF16) :=
    fun b ↦ by cases b <;> simp [b2z, b2k]
  let w := u.add v
  let c : Fin 4 → ZMod 2 := ![b2z w.b0, b2z w.b1, b2z w.b2, b2z w.b3]
  have hc0 := Fintype.linearIndependent_iff.mp basisGF16.linearIndependent c (by
    rw [Fin.sum_univ_four]
    simpa [c, w, eval4, basisGF16_apply, Algebra.smul_def, hb2z] using hdiff)
  have hxor : ∀ a b : Bool, b2z (a ^^ b) = 0 → a = b := fun a b h ↦ by
    cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
  cases u; cases v; congr 1
  · exact hxor _ _ (by simpa [c, w, Vec4.add] using hc0 0)
  · exact hxor _ _ (by simpa [c, w, Vec4.add] using hc0 1)
  · exact hxor _ _ (by simpa [c, w, Vec4.add] using hc0 2)
  · exact hxor _ _ (by simpa [c, w, Vec4.add] using hc0 3)

private lemma eval4_surjective : Function.Surjective eval4 := fun y ↦ by
  have hy : ∑ i : Fin 4, basisGF16.repr y i • α4 ^ (i : ℕ) = y := by
    simpa [basisGF16_apply] using basisGF16.sum_repr y
  let c := basisGF16.repr y
  refine ⟨⟨decide (c 0 = 1), decide (c 1 = 1), decide (c 2 = 1), decide (c 3 = 1)⟩, ?_⟩
  rw [← hy, Fin.sum_univ_four]
  have hite : ∀ z : ZMod 2, (b2k (decide (z = 1)) : GF16) = z • (1 : GF16) :=
    fun z ↦ by rcases zmod2_eq_zero_or_one z with rfl | rfl <;> simp [b2k]
  simp [eval4, c, hite]

private def allBools : List Bool := [false, true]
private def allPairs2 : List (Bool × Bool) :=
  [(false, false), (false, true), (true, false), (true, true)]
private def nonzeroPairs2 : List (Bool × Bool) :=
  [(false, true), (true, false), (true, true)]
private def allVec4 : List Vec4 :=
  allBools.flatMap fun b0 ↦ allBools.flatMap fun b1 ↦
  allBools.flatMap fun b2 ↦ allBools.map fun b3 ↦ ⟨b0, b1, b2, b3⟩

private lemma mem_allVec4 (v : Vec4) : v ∈ allVec4 := by
  cases v with | mk b0 b1 b2 b3 => cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
private lemma mem_allPairs2 (p : Bool × Bool) : p ∈ allPairs2 := by
  rcases p with ⟨p1, p2⟩; cases p1 <;> cases p2 <;> decide
private lemma mem_nonzeroPairs2_of_ne (c : Fin 2 → ZMod 2) (hc : c ≠ 0) :
    (decide (c 0 = 1), decide (c 1 = 1)) ∈ nonzeroPairs2 := by
  rcases zmod2_eq_zero_or_one (c 0) with h0 | h0 <;>
    rcases zmod2_eq_zero_or_one (c 1) with h1 | h1
  · exfalso; exact hc (funext fun i ↦ by fin_cases i <;> assumption)
  all_goals simp [h0, h1, nonzeroPairs2]
private lemma zmod2_fin2_eq_of_decide_eq {a b : Fin 2 → ZMod 2}
    (h : (decide (a 0 = 1), decide (a 1 = 1)) = (decide (b 0 = 1), decide (b 1 = 1))) : a = b := by
  have h0 := congrArg Prod.fst h; have h1 := congrArg Prod.snd h
  ext i; fin_cases i
  · rcases zmod2_eq_zero_or_one (a 0) with ha | ha <;>
      rcases zmod2_eq_zero_or_one (b 0) with hb | hb <;> simp_all
  · rcases zmod2_eq_zero_or_one (a 1) with ha | ha <;>
      rcases zmod2_eq_zero_or_one (b 1) with hb | hb <;> simp_all

private def vec4Lin2 (x y : Vec4) (p : Bool × Bool) : Vec4 :=
  let s := if p.1 then x else Vec4.zero; if p.2 then s.add y else s
private lemma eval4_vec4Lin2 (x y : Vec4) (p : Bool × Bool) :
    eval4 (vec4Lin2 x y p) = b2k p.1 * eval4 x + b2k p.2 * eval4 y := by
  rcases p with ⟨p1, p2⟩; cases p1 <;> cases p2 <;> simp [vec4Lin2, eval4_add, eval4_zero, b2k]

private def ex517PosCheck : Bool :=
  let a4 := Vec4.gen.pow 4; let a11 := Vec4.gen.pow 11
  allPairs2.all fun a ↦ allPairs2.all fun b ↦
  nonzeroPairs2.all fun c ↦ nonzeroPairs2.all fun d ↦
    let u1 := (vec4Lin2 Vec4.one Vec4.gen a).add (vec4Lin2 Vec4.zero a11 c)
    let u2 := vec4Lin2 Vec4.one a4 c
    let v1 := (vec4Lin2 Vec4.one Vec4.gen b).add (vec4Lin2 Vec4.zero a11 d)
    let v2 := vec4Lin2 Vec4.one a4 d
    !(u1.mul v2 == v1.mul u2) || (a == b && c == d)
private theorem ex517PosCheck_true : ex517PosCheck = true := by decide

private def ex517NegCheck : Bool :=
  let a2 := Vec4.gen.pow 2
  allVec4.all fun x2 ↦ allPairs2.any fun a ↦ allPairs2.any fun b ↦
  nonzeroPairs2.any fun c ↦ nonzeroPairs2.any fun d ↦
    let u1 := (vec4Lin2 Vec4.one Vec4.gen a).add (vec4Lin2 Vec4.zero x2 c)
    let u2 := vec4Lin2 Vec4.one a2 c
    let v1 := (vec4Lin2 Vec4.one Vec4.gen b).add (vec4Lin2 Vec4.zero x2 d)
    let v2 := vec4Lin2 Vec4.one a2 d
    (u1.mul v2 == v1.mul u2) && !(a == b && c == d)
private theorem ex517NegCheck_true : ex517NegCheck = true := by decide

/-- The positive $2 \times 4$ matrix of Example 5.17 (`ex:dependence_from_Gi`):
$G = \begin{pmatrix} 1 & \alpha & 0 & \alpha^{11} \\ 0 & 0 & 1 & \alpha^4 \end{pmatrix}$. -/
def ex517PosMatrix {K : Type*} [Field K] (α : K) : Matrix (Fin 2) (Fin 4) K :=
  !![1, α, 0, α ^ 11; 0, 0, 1, α ^ 4]

/-- The negative-family $2 \times 4$ matrix of Example 5.17 (`ex:dependence_from_Gi`):
$G(x_2) = \begin{pmatrix} 1 & \alpha & 0 & x_2 \\ 0 & 0 & 1 & \alpha^2 \end{pmatrix}$. -/
def ex517NegMatrix {K : Type*} [Field K] (α x₂ : K) : Matrix (Fin 2) (Fin 4) K :=
  !![1, α, 0, x₂; 0, 0, 1, α ^ 2]

private lemma vec4_lin2_inj_of_decide (v₁ v₂ : Vec4)
    (hchk : (allPairs2.all fun a ↦ allPairs2.all fun b ↦
      !(vec4Lin2 v₁ v₂ a == vec4Lin2 v₁ v₂ b) || (a == b)) = true) :
    Function.Injective (QMatroid.matrixToLinearMap (ZMod 2)
      (!![eval4 v₁, eval4 v₂] : Matrix (Fin 1) (Fin 2) GF16)) := by
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq,
    beq_eq_false_iff_ne] at hchk
  intro a b hab; have h0 := congrFun hab 0
  simp only [QMatroid.matrixToLinearMap_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, zmod2_toBool_mul] at h0
  have hv := eval4_injective (by simpa [eval4_vec4Lin2] using h0 :
    eval4 (vec4Lin2 v₁ v₂ (decide (a 0 = 1), decide (a 1 = 1))) =
      eval4 (vec4Lin2 v₁ v₂ (decide (b 0 = 1), decide (b 1 = 1))))
  rcases hchk _ (mem_allPairs2 _) _ (mem_allPairs2 _) with hne | hp
  · exact absurd hv hne
  · exact zmod2_fin2_eq_of_decide_eq hp

private lemma ex517Pos_G1_inj : Function.Injective
    (QMatroid.matrixToLinearMap (ZMod 2) (!![1, α4] : Matrix (Fin 1) (Fin 2) GF16)) := by
  simpa [eval4_one, eval4_gen] using vec4_lin2_inj_of_decide Vec4.one Vec4.gen (by decide)

private lemma ex517Pos_G2_inj : Function.Injective
    (QMatroid.matrixToLinearMap (ZMod 2) (!![1, α4 ^ 4] : Matrix (Fin 1) (Fin 2) GF16)) := by
  simpa [eval4_pow, eval4_one, eval4_gen] using
    vec4_lin2_inj_of_decide Vec4.one (Vec4.gen.pow 4) (by decide)

private lemma ex517Neg_G2_inj : Function.Injective
    (QMatroid.matrixToLinearMap (ZMod 2) (!![1, α4 ^ 2] : Matrix (Fin 1) (Fin 2) GF16)) := by
  simpa [eval4_pow, eval4_one, eval4_gen] using
    vec4_lin2_inj_of_decide Vec4.one (Vec4.gen.pow 2) (by decide)

private lemma ex517PosMatrix_eq_fromBlocks {K : Type*} [Field K] (α : K) :
    ex517PosMatrix α =
      (Matrix.fromBlocks (!![1, α] : Matrix (Fin 1) (Fin 2) K)
        (!![0, α ^ 11] : Matrix (Fin 1) (Fin 2) K) 0
        (!![1, α ^ 4] : Matrix (Fin 1) (Fin 2) K)).reindex finSumFinEquiv finSumFinEquiv := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma ex517NegMatrix_eq_fromBlocks {K : Type*} [Field K] (α x₂ : K) :
    ex517NegMatrix α x₂ =
      (Matrix.fromBlocks (!![1, α] : Matrix (Fin 1) (Fin 2) K)
        (!![0, x₂] : Matrix (Fin 1) (Fin 2) K) 0
        (!![1, α ^ 2] : Matrix (Fin 1) (Fin 2) K)).reindex finSumFinEquiv finSumFinEquiv := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma map_ex517PosMatrix {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (α : K) (hα : α ^ 4 = α + 1) :
    (ex517PosMatrix α4).map (liftGF16 α hα) = ex517PosMatrix α := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ex517PosMatrix, liftGF16_α4, map_pow, map_one, map_zero]

/-- Example 5.17 (`ex:dependence_from_Gi`), positive claim on `GF16`: the column $q$-system of
`ex517PosMatrix α4` is a $2$-club of rank $4$ in $\mathrm{PG}(1, 2^4)$. -/
theorem ex517Pos_isIClub_GF16 :
    IsIClub GF16 2 4 (matrixSystem (ZMod 2) (ex517PosMatrix α4)) := by
  rw [ex517PosMatrix_eq_fromBlocks α4]
  refine (blockMatrix_represents_and_isIClub_iff (by decide)
    (!![1, α4] : Matrix (Fin 1) (Fin 2) GF16) (!![1, α4 ^ 4] : Matrix (Fin 1) (Fin 2) GF16)
    (!![0, α4 ^ 11] : Matrix (Fin 1) (Fin 2) GF16) ex517Pos_G1_inj ex517Pos_G2_inj).2.mpr ?_
  intro a b c d hc hd heq
  let pa := (decide (a 0 = 1), decide (a 1 = 1)); let pb := (decide (b 0 = 1), decide (b 1 = 1))
  let pc := (decide (c 0 = 1), decide (c 1 = 1)); let pd := (decide (d 0 = 1), decide (d 1 = 1))
  have hchk := ex517PosCheck_true
  simp only [ex517PosCheck, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_true, beq_iff_eq, beq_eq_false_iff_ne] at hchk
  have hspec := hchk pa (mem_allPairs2 pa) pb (mem_allPairs2 pb)
    pc (mem_nonzeroPairs2_of_ne c hc) pd (mem_nonzeroPairs2_of_ne d hd)
  have hmul_eq :
      ((vec4Lin2 Vec4.one Vec4.gen pa).add (vec4Lin2 Vec4.zero (Vec4.gen.pow 11) pc)).mul
        (vec4Lin2 Vec4.one (Vec4.gen.pow 4) pd) =
      ((vec4Lin2 Vec4.one Vec4.gen pb).add (vec4Lin2 Vec4.zero (Vec4.gen.pow 11) pd)).mul
        (vec4Lin2 Vec4.one (Vec4.gen.pow 4) pc) := eval4_injective (by
    simp only [eval4_mul, eval4_add, eval4_vec4Lin2, eval4_pow, eval4_one, eval4_zero, eval4_gen,
      mul_one, mul_zero, zero_add]
    simpa [QMatroid.matrixToLinearMap_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      zmod2_toBool_mul, pa, pb, pc, pd] using heq)
  rcases hspec with hne | ⟨hpab, hpcd⟩
  · exact absurd hmul_eq hne
  · exact ⟨zmod2_fin2_eq_of_decide_eq hpab, zmod2_fin2_eq_of_decide_eq hpcd⟩

/-- Example 5.17 (`ex:dependence_from_Gi`), positive claim on `GF16`. -/
theorem ex517Pos_represents_GF16 :
    (QMatroid.ofMatrix (ZMod 2) (ex517PosMatrix α4)).IsEquiv
      (freeProduct (QMatroid.uniform (ZMod 2) (Fin 2 → ZMod 2) 1)
        (QMatroid.uniform (ZMod 2) (Fin 2 → ZMod 2) 1)) := by
  have hclub := ex517Pos_isIClub_GF16
  rw [ex517PosMatrix_eq_fromBlocks α4] at hclub ⊢
  exact (blockMatrix_represents_and_isIClub_iff (by decide)
    (!![1, α4] : Matrix (Fin 1) (Fin 2) GF16) (!![1, α4 ^ 4] : Matrix (Fin 1) (Fin 2) GF16)
    (!![0, α4 ^ 11] : Matrix (Fin 1) (Fin 2) GF16) ex517Pos_G1_inj ex517Pos_G2_inj).1.mpr hclub

/-- Example 5.17 (`ex:dependence_from_Gi`), positive claim over any field `K` containing a root
$\alpha$ of $X^4 + X + 1$. -/
theorem ex517Pos_represents {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (α : K) (hα : α ^ 4 = α + 1) :
    (QMatroid.ofMatrix (ZMod 2) (ex517PosMatrix α)).IsEquiv
      (freeProduct (QMatroid.uniform (ZMod 2) (Fin 2 → ZMod 2) 1)
        (QMatroid.uniform (ZMod 2) (Fin 2 → ZMod 2) 1)) := by
  rw [← map_ex517PosMatrix α hα, QMatroid.ofMatrix_map_algHom]; exact ex517Pos_represents_GF16

/-- Example 5.17 (`ex:dependence_from_Gi`), $2$-club statement over any field `K` containing a root
$\alpha$ of $X^4 + X + 1$. -/
theorem ex517Pos_isIClub {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (α : K) (hα : α ^ 4 = α + 1) :
    IsIClub K 2 4 (matrixSystem (ZMod 2) (ex517PosMatrix α)) := by
  rw [← map_ex517PosMatrix α hα]
  exact isIClub_matrixSystem_map_algHom (liftGF16 α hα) (ex517PosMatrix α4) ex517Pos_isIClub_GF16

/-- Example 5.17 (`ex:dependence_from_Gi`), cyclic-flat characterization: the cyclic flats of
$M[G]$ are $\mathbf{0}$, $\mathbb{F}_2^2 \oplus \mathbf{0}$, and $\mathbb{F}_2^4$, with ranks
$0$, $1$, and $2$. -/
theorem ex517Pos_isCyclicFlat_iff {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (α : K) (hα : α ^ 4 = α + 1) :
    (∀ Z : Submodule (ZMod 2) (Fin 4 → ZMod 2),
      (QMatroid.ofMatrix (ZMod 2) (ex517PosMatrix α)).IsCyclicFlat Z ↔
        Z = ⊥ ∨ Z = finLeftSubmodule 2 2 ∨ Z = ⊤) ∧
    (QMatroid.ofMatrix (ZMod 2) (ex517PosMatrix α)).rk ⊥ = 0 ∧
    (QMatroid.ofMatrix (ZMod 2) (ex517PosMatrix α)).rk (finLeftSubmodule 2 2) = 1 ∧
    (QMatroid.ofMatrix (ZMod 2) (ex517PosMatrix α)).rk ⊤ = 2 := by
  rw [← map_ex517PosMatrix α hα, QMatroid.ofMatrix_map_algHom]
  have hrep := ex517Pos_represents_GF16
  rw [ex517PosMatrix_eq_fromBlocks α4] at hrep ⊢
  obtain ⟨hcf, hrk1, hrk2⟩ := ofMatrix_block_isCyclicFlat_iff (by decide) (by decide)
    (!![1, α4] : Matrix (Fin 1) (Fin 2) GF16) (!![1, α4 ^ 4] : Matrix (Fin 1) (Fin 2) GF16)
    (!![0, α4 ^ 11] : Matrix (Fin 1) (Fin 2) GF16) ex517Pos_G1_inj hrep
  exact ⟨hcf, QMatroid.rk_bot _, hrk1, by rw [QMatroid.rk_top, hrk2]⟩

/-- Example 5.17 (`ex:dependence_from_Gi`), negative claim on `GF16`. -/
theorem ex517Neg_not_represents_GF16 (x₂ : GF16) :
    ¬ (QMatroid.ofMatrix (ZMod 2) (ex517NegMatrix α4 x₂)).IsEquiv
      (freeProduct (QMatroid.uniform (ZMod 2) (Fin 2 → ZMod 2) 1)
        (QMatroid.uniform (ZMod 2) (Fin 2 → ZMod 2) 1)) := by
  intro hrep; rw [ex517NegMatrix_eq_fromBlocks α4 x₂] at hrep
  have hiff := blockMatrix_represents_and_isIClub_iff (by decide)
    (!![1, α4] : Matrix (Fin 1) (Fin 2) GF16) (!![1, α4 ^ 2] : Matrix (Fin 1) (Fin 2) GF16)
    (!![0, x₂] : Matrix (Fin 1) (Fin 2) GF16) ex517Pos_G1_inj ex517Neg_G2_inj
  have hcol := hiff.2.mp (hiff.1.mp hrep)
  rcases eval4_surjective x₂ with ⟨vx, rfl⟩
  have hchk := ex517NegCheck_true
  simp only [ex517NegCheck, List.all_eq_true, List.any_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', beq_iff_eq] at hchk
  rcases hchk vx (mem_allVec4 vx) with ⟨pa, _, pb, _, pc, hpc, pd, hpd, hmul, hne⟩
  let toVec : Bool × Bool → Fin 2 → ZMod 2 := fun p ↦ ![if p.1 then 1 else 0, if p.2 then 1 else 0]
  have htoVec_inj : Function.Injective toVec := by
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩ h
    have h0 : (if a1 then (1 : ZMod 2) else 0) = if b1 then 1 else 0 := congrFun h 0
    have h1 : (if a2 then (1 : ZMod 2) else 0) = if b2 then 1 else 0 := congrFun h 1
    exact Prod.ext (by cases a1 <;> cases b1 <;> first | rfl | exact absurd h0 (by decide))
      (by cases a2 <;> cases b2 <;> first | rfl | exact absurd h1 (by decide))
  have hnz : ∀ p ∈ nonzeroPairs2, toVec p ≠ 0 := fun p hp h0 ↦ by
    have h1 : (if p.1 then (1 : ZMod 2) else 0) = 0 := congrFun h0 0
    have h2 : (if p.2 then (1 : ZMod 2) else 0) = 0 := congrFun h0 1
    rcases p with ⟨p1, p2⟩; cases p1 <;> cases p2
    · exact absurd hp (by decide)
    · exact absurd h2 (by decide)
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
  have hmul_eval := congrArg eval4 hmul
  simp only [eval4_mul, eval4_add, eval4_vec4Lin2, eval4_pow, eval4_one, eval4_zero, eval4_gen,
    mul_one, mul_zero, zero_add] at hmul_eval
  have heval_lin : ∀ (t₁ t₂ : GF16) (p : Bool × Bool),
      QMatroid.matrixToLinearMap (ZMod 2) (!![t₁, t₂] : Matrix (Fin 1) (Fin 2) GF16) (toVec p) 0 =
        b2k p.1 * t₁ + b2k p.2 * t₂ := fun t₁ t₂ p ↦ by
    rcases p with ⟨p1, p2⟩; cases p1 <;> cases p2 <;> simp [QMatroid.matrixToLinearMap_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, toVec, b2k]
  have hcross :
      (QMatroid.matrixToLinearMap (ZMod 2) (!![1, α4] : Matrix (Fin 1) (Fin 2) GF16) (toVec pa) 0 +
        QMatroid.matrixToLinearMap (ZMod 2) (!![0, eval4 vx] : Matrix (Fin 1) (Fin 2) GF16)
          (toVec pc) 0) *
      QMatroid.matrixToLinearMap (ZMod 2) (!![1, α4 ^ 2] : Matrix (Fin 1) (Fin 2) GF16)
        (toVec pd) 0 =
      (QMatroid.matrixToLinearMap (ZMod 2) (!![1, α4] : Matrix (Fin 1) (Fin 2) GF16) (toVec pb) 0 +
        QMatroid.matrixToLinearMap (ZMod 2) (!![0, eval4 vx] : Matrix (Fin 1) (Fin 2) GF16)
          (toVec pd) 0) *
      QMatroid.matrixToLinearMap (ZMod 2) (!![1, α4 ^ 2] : Matrix (Fin 1) (Fin 2) GF16)
        (toVec pc) 0 := by simp only [heval_lin, mul_one, mul_zero, zero_add]; exact hmul_eval
  rcases hcol (toVec pa) (toVec pb) (toVec pc) (toVec pd) (hnz pc hpc) (hnz pd hpd) hcross with
    ⟨hab, hcd⟩
  rw [htoVec_inj hab, htoVec_inj hcd] at hne; simp at hne

/-- Example 5.17 (`ex:dependence_from_Gi`), negative claim over any degree-$4$ extension `K` of
$\mathbb{F}_2$ with $\alpha^4 = \alpha + 1$. -/
theorem ex517Neg_not_represents {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (hdim : Module.finrank (ZMod 2) K = 4) (α : K) (hα : α ^ 4 = α + 1) (x₂ : K) :
    ¬ (QMatroid.ofMatrix (ZMod 2) (ex517NegMatrix α x₂)).IsEquiv
      (freeProduct (QMatroid.uniform (ZMod 2) (Fin 2 → ZMod 2) 1)
        (QMatroid.uniform (ZMod 2) (Fin 2 → ZMod 2) 1)) := by
  have : FiniteDimensional (ZMod 2) K := Module.finite_of_finrank_pos (by omega)
  let σ := liftGF16 α hα
  have hσ_surj : Function.Surjective σ := fun y ↦ by
    have htop : LinearMap.range σ.toLinearMap = ⊤ := Submodule.eq_top_of_finrank_eq (by
      rw [LinearMap.finrank_range_of_inj σ.injective, finrank_GF16, hdim])
    exact Submodule.eq_top_iff'.mp htop y
  rcases hσ_surj x₂ with ⟨y, rfl⟩
  have hmap : (ex517NegMatrix α4 y).map σ = ex517NegMatrix α (σ y) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ex517NegMatrix, σ, liftGF16_α4, map_pow, map_one, map_zero]
  rw [← hmap, QMatroid.ofMatrix_map_algHom]; exact ex517Neg_not_represents_GF16 y

end Example517

/-! ### 3. Section 5.2 Final Construction: $2$-Club of Rank $5$ in $\mathrm{PG}(1, 2^7)$ -/

section Section52Club

/-- The primitive polynomial $X^7 + X + 1 \in \mathbb{F}_2[X]$ defining $\mathbb{F}_{2^7}$. -/
def f7 : Polynomial (ZMod 2) := Polynomial.X ^ 7 + Polynomial.X + 1

theorem f7_def : f7 = Polynomial.X ^ 7 + Polynomial.X + 1 := by rfl

theorem natDegree_f7 : f7.natDegree = 7 := by rw [f7_def]; compute_degree!

theorem monic_f7 : f7.Monic := by rw [f7_def]; monicity!

private lemma poly_deg3_zmod2_eq {g : Polynomial (ZMod 2)} (hd : g.natDegree = 3)
    (he0 : g.eval 0 ≠ 0) (he1 : g.eval 1 ≠ 0) :
    g = Polynomial.X ^ 3 + Polynomial.X + 1 ∨ g = Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1 := by
  have hg0 : g ≠ 0 := fun h ↦ by rw [h] at hd; simp at hd
  have hgeq : g = Polynomial.C (g.coeff 0) + Polynomial.C (g.coeff 1) * Polynomial.X +
      Polynomial.C (g.coeff 2) * Polynomial.X ^ 2 +
      Polynomial.C (g.coeff 3) * Polynomial.X ^ 3 := by
    ext n; match n with
    | 0 => simp
    | 1 => simp
    | 2 => simp
    | 3 => simp
    | n + 4 => simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < n + 4)]
  have hc3 : g.coeff 3 = 1 := zmod2_eq_one_of_ne_zero (by
    have := Polynomial.leadingCoeff_ne_zero.mpr hg0; rwa [Polynomial.leadingCoeff, hd] at this)
  have hc0 : g.coeff 0 = 1 := zmod2_eq_one_of_ne_zero (by rw [hgeq] at he0; simpa using he0)
  rcases zmod2_eq_zero_or_one (g.coeff 1) with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one (g.coeff 2) with h2 | h2
  · rw [hgeq, hc0, hc3, h1, h2] at he1
    simp only [map_zero, zero_mul, add_zero, map_one, one_mul, Polynomial.eval_add,
      Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X] at he1
    exact absurd (by decide) he1
  · right; rw [hgeq, hc0, hc3, h1, h2]; simp only [map_zero, zero_mul, add_zero, map_one, one_mul]
    ring
  · left; rw [hgeq, hc0, hc3, h1, h2]; simp only [map_zero, zero_mul, add_zero, map_one, one_mul]
    ring
  · rw [hgeq, hc0, hc3, h1, h2] at he1
    simp only [map_one, one_mul, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_pow,
      Polynomial.eval_X] at he1
    exact absurd (by decide) he1

/-- $X^7 + X + 1$ is irreducible over $\mathbb{F}_2$. -/
theorem irreducible_f7 : Irreducible f7 := by
  refine zmod2_poly_irreducible_of_no_small_dvd monic_f7 (by rw [natDegree_f7]; decide)
    (by simp [f7_def]) (by simp only [f7_def, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one]; decide) fun g ⟨q, hfq⟩ hge hle he0 he1 ↦ ?_
  rw [natDegree_f7] at hle
  have h2 : (2 : Polynomial (ZMod 2)) = 0 := by
    rw [← map_ofNat Polynomial.C 2, show (2 : ZMod 2) = 0 by decide, map_zero]
  have hcases : g.natDegree = 2 ∨ g.natDegree = 3 := by omega
  rcases hcases with hg2 | hg3
  · have hg_val := poly_deg2_zmod2_eq hg2 he0 he1
    have hrem : f7 = (Polynomial.X ^ 5 + Polynomial.X ^ 4 + Polynomial.X ^ 2 + Polynomial.X) * g +
        1 := by
      rw [f7_def, hg_val]
      linear_combination -(Polynomial.X ^ 6 + Polynomial.X ^ 5 + Polynomial.X ^ 4 +
        Polynomial.X ^ 3 + Polynomial.X ^ 2) * h2
    have hdvd1 : g ∣ 1 := ⟨q - (Polynomial.X ^ 5 + Polynomial.X ^ 4 + Polynomial.X ^ 2 +
        Polynomial.X), by
      have : g * q = (Polynomial.X ^ 5 + Polynomial.X ^ 4 + Polynomial.X ^ 2 + Polynomial.X) * g +
          1 := hfq.symm.trans hrem
      linear_combination -this⟩
    have hdeg1 := Polynomial.natDegree_le_of_dvd hdvd1 one_ne_zero
    rw [hg2, Polynomial.natDegree_one] at hdeg1; omega
  · rcases poly_deg3_zmod2_eq hg3 he0 he1 with hg_val | hg_val
    · have hrem : f7 = (Polynomial.X ^ 4 + Polynomial.X ^ 2 + Polynomial.X + 1) * g +
          Polynomial.X := by
        rw [f7_def, hg_val]
        linear_combination -(Polynomial.X ^ 5 + Polynomial.X ^ 4 + Polynomial.X ^ 3 +
          Polynomial.X ^ 2 + Polynomial.X) * h2
      have hdvdX : g ∣ Polynomial.X := ⟨q - (Polynomial.X ^ 4 + Polynomial.X ^ 2 +
          Polynomial.X + 1), by
        have : g * q = (Polynomial.X ^ 4 + Polynomial.X ^ 2 + Polynomial.X + 1) * g +
            Polynomial.X := hfq.symm.trans hrem
        linear_combination -this⟩
      have hdegX := Polynomial.natDegree_le_of_dvd hdvdX Polynomial.X_ne_zero
      rw [hg3, Polynomial.natDegree_X] at hdegX; omega
    · have hrem : f7 = (Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1) * g +
          Polynomial.X := by
        rw [f7_def, hg_val]
        linear_combination -(Polynomial.X ^ 6 + Polynomial.X ^ 5 + Polynomial.X ^ 4 +
          Polynomial.X ^ 3 + Polynomial.X ^ 2) * h2
      have hdvdX : g ∣ Polynomial.X := ⟨q - (Polynomial.X ^ 4 + Polynomial.X ^ 3 +
          Polynomial.X ^ 2 + 1), by
        have : g * q = (Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1) * g +
            Polynomial.X := hfq.symm.trans hrem
        linear_combination -this⟩
      have hdegX := Polynomial.natDegree_le_of_dvd hdvdX Polynomial.X_ne_zero
      rw [hg3, Polynomial.natDegree_X] at hdegX; omega

/-- The concrete finite field $\mathbb{F}_{2^7} = \mathbb{F}_2[X]/(X^7 + X + 1)$. -/
def GF128 : Type := AdjoinRoot f7

instance instFieldGF128 : Field GF128 := by
  have : Fact (Irreducible f7) := ⟨irreducible_f7⟩
  exact inferInstanceAs (Field (AdjoinRoot f7))

instance instAlgebraZMod2GF128 : Algebra (ZMod 2) GF128 :=
  inferInstanceAs (Algebra (ZMod 2) (AdjoinRoot f7))

/-- The primitive root $\alpha \in \mathbb{F}_{2^7}$ satisfying $\alpha^7 + \alpha + 1 = 0$. -/
def α7 : GF128 := AdjoinRoot.root f7

theorem α7_pow_seven : α7 ^ 7 + α7 + 1 = 0 := by
  have h0 : Polynomial.aeval α7 f7 = 0 := by
    change Polynomial.aeval (AdjoinRoot.root f7) f7 = 0
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  simpa only [f7_def, map_add, map_pow, map_one, Polynomial.aeval_X] using h0

private def basisGF128 : Module.Basis (Fin 7) (ZMod 2) GF128 :=
  (AdjoinRoot.powerBasis monic_f7.ne_zero).basis.reindex
    (finCongr (by rw [AdjoinRoot.powerBasis_dim, natDegree_f7]))

private lemma basisGF128_apply (i : Fin 7) : basisGF128 i = α7 ^ (i : ℕ) := by
  change ((AdjoinRoot.powerBasis monic_f7.ne_zero).basis.reindex
      (finCongr (by rw [AdjoinRoot.powerBasis_dim, natDegree_f7]))) i =
    AdjoinRoot.root f7 ^ (i : ℕ)
  rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis_gen]
  rfl

theorem finrank_GF128 : Module.finrank (ZMod 2) GF128 = 7 := by
  let pb := AdjoinRoot.powerBasis monic_f7.ne_zero
  change Module.finrank (ZMod 2) (AdjoinRoot f7) = 7
  rw [pb.finrank, AdjoinRoot.powerBasis_dim, natDegree_f7]

instance instFiniteDimensionalZMod2GF128 : FiniteDimensional (ZMod 2) GF128 :=
  Module.finite_of_finrank_pos (by rw [finrank_GF128]; decide)

private def liftGF128 {K : Type*} [Field K] [Algebra (ZMod 2) K] (α : K)
    (hα : α ^ 7 + α + 1 = 0) : GF128 →ₐ[ZMod 2] K :=
  AdjoinRoot.liftAlgHom f7 (Algebra.ofId (ZMod 2) K) α (by
    rw [f7_def, Polynomial.eval₂_add, Polynomial.eval₂_add, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_one]; exact hα)

private lemma liftGF128_α7 {K : Type*} [Field K] [Algebra (ZMod 2) K] (α : K)
    (hα : α ^ 7 + α + 1 = 0) : liftGF128 α hα α7 = α :=
  AdjoinRoot.liftAlgHom_root f7 (Algebra.ofId (ZMod 2) K) α _

private structure Vec7 where (b0 b1 b2 b3 b4 b5 b6 : Bool) deriving DecidableEq

private def Vec7.zero : Vec7 := ⟨false, false, false, false, false, false, false⟩
private def Vec7.one : Vec7 := ⟨true, false, false, false, false, false, false⟩
private def Vec7.gen : Vec7 := ⟨false, true, false, false, false, false, false⟩
private def Vec7.add (u v : Vec7) : Vec7 :=
  ⟨u.b0 ^^ v.b0, u.b1 ^^ v.b1, u.b2 ^^ v.b2, u.b3 ^^ v.b3,
   u.b4 ^^ v.b4, u.b5 ^^ v.b5, u.b6 ^^ v.b6⟩
private def Vec7.mulX (u : Vec7) : Vec7 := ⟨u.b6, u.b0 ^^ u.b6, u.b1, u.b2, u.b3, u.b4, u.b5⟩

private def Vec7.mul (u v : Vec7) : Vec7 :=
  let s0 := if v.b0 then u else Vec7.zero
  let u1 := u.mulX; let s1 := if v.b1 then s0.add u1 else s0
  let u2 := u1.mulX; let s2 := if v.b2 then s1.add u2 else s1
  let u3 := u2.mulX; let s3 := if v.b3 then s2.add u3 else s2
  let u4 := u3.mulX; let s4 := if v.b4 then s3.add u4 else s3
  let u5 := u4.mulX; let s5 := if v.b5 then s4.add u5 else s4
  let u6 := u5.mulX; if v.b6 then s5.add u6 else s5

private def eval7 {K : Type*} [Field K] (α : K) (v : Vec7) : K :=
  b2k v.b0 + b2k v.b1 * α + b2k v.b2 * α ^ 2 + b2k v.b3 * α ^ 3 +
  b2k v.b4 * α ^ 4 + b2k v.b5 * α ^ 5 + b2k v.b6 * α ^ 6

private lemma eval7_zero {K : Type*} [Field K] (α : K) :
    eval7 α Vec7.zero = 0 := by simp [eval7, Vec7.zero, b2k]

private lemma eval7_one {K : Type*} [Field K] (α : K) :
    eval7 α Vec7.one = 1 := by simp [eval7, Vec7.one, b2k]

private lemma eval7_gen {K : Type*} [Field K] (α : K) :
    eval7 α Vec7.gen = α := by simp [eval7, Vec7.gen, b2k]

private lemma eval7_add {K : Type*} [Field K] [Algebra (ZMod 2) K] (α : K) (u v : Vec7) :
    eval7 α (u.add v) = eval7 α u + eval7 α v := by simp only [eval7, Vec7.add, b2k_xor]; ring

private lemma eval7_mulX {K : Type*} [Field K] [Algebra (ZMod 2) K] (α : K)
    (hα : α ^ 7 + α + 1 = 0) (u : Vec7) : eval7 α u.mulX = eval7 α u * α := by
  have hα' : α ^ 7 = α + 1 := by
    linear_combination hα - add_self_eq_zero_of_algebra_zmod2 (α + 1)
  simp only [eval7, Vec7.mulX, b2k_xor]; linear_combination -(b2k u.b6 : K) * hα'

private lemma eval7_mul {K : Type*} [Field K] [Algebra (ZMod 2) K] (α : K)
    (hα : α ^ 7 + α + 1 = 0) (u v : Vec7) : eval7 α (u.mul v) = eval7 α u * eval7 α v := by
  have hite : ∀ b s w, eval7 α (if b then Vec7.add s w else s) = eval7 α s + b2k b * eval7 α w :=
    fun b s w ↦ by cases b <;> simp [eval7_add, b2k]
  have hs0 : eval7 α (if v.b0 then u else Vec7.zero) = b2k v.b0 * eval7 α u := by
    cases v.b0 <;> simp [eval7_zero, b2k]
  simp only [Vec7.mul, hite, eval7_mulX α hα, hs0]; simp only [eval7]; ring

private lemma eval7_injective {K : Type*} [Field K] [Algebra (ZMod 2) K] (α : K)
    (hα : α ^ 7 + α + 1 = 0) : Function.Injective (eval7 α) := by
  have hli7 : LinearIndependent (ZMod 2) (fun i : Fin 7 ↦ α ^ (i : ℕ)) := by
    have hmap := basisGF128.linearIndependent.map' (liftGF128 α hα).toLinearMap
      (LinearMap.ker_eq_bot.mpr (liftGF128 α hα).injective)
    have hfun :
        (⇑(liftGF128 α hα).toLinearMap ∘ ⇑basisGF128) = fun i : Fin 7 ↦ α ^ (i : ℕ) :=
      funext fun i ↦ by
        rw [Function.comp_apply, AlgHom.toLinearMap_apply, basisGF128_apply, map_pow,
          liftGF128_α7]
    rwa [hfun] at hmap
  intro u v huv
  have hdiff : eval7 α (u.add v) = 0 := by
    rw [eval7_add, huv, add_self_eq_zero_of_algebra_zmod2]
  let b2z : Bool → ZMod 2 := fun b ↦ if b then 1 else 0
  have hb2z : ∀ b, algebraMap (ZMod 2) K (b2z b) = (b2k b : K) := fun b ↦ by
    cases b <;> simp [b2z, b2k]
  let w := u.add v
  let c : Fin 7 → ZMod 2 := ![b2z w.b0, b2z w.b1, b2z w.b2, b2z w.b3, b2z w.b4, b2z w.b5, b2z w.b6]
  have hc0 := Fintype.linearIndependent_iff.mp hli7 c (by
    rw [Fin.sum_univ_seven]; simpa [c, w, eval7, Algebra.smul_def, hb2z] using hdiff)
  have hxor : ∀ a b : Bool, b2z (a ^^ b) = 0 → a = b := fun a b h ↦ by
    cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
  cases u; cases v; congr 1
  · exact hxor _ _ (by simpa [c, w, Vec7.add] using hc0 0)
  · exact hxor _ _ (by simpa [c, w, Vec7.add] using hc0 1)
  · exact hxor _ _ (by simpa [c, w, Vec7.add] using hc0 2)
  · exact hxor _ _ (by simpa [c, w, Vec7.add] using hc0 3)
  · exact hxor _ _ (by simpa [c, w, Vec7.add] using hc0 4)
  · exact hxor _ _ (by simpa [c, w, Vec7.add] using hc0 5)
  · exact hxor _ _ (by simpa [c, w, Vec7.add] using hc0 6)

private def allTriples3 : List (Bool × Bool × Bool) :=
  allBools.flatMap fun b0 ↦ allBools.flatMap fun b1 ↦ allBools.map fun b2 ↦ (b0, b1, b2)

private def nonzeroTriples3 : List (Bool × Bool × Bool) :=
  [(false, false, true), (false, true, false), (false, true, true),
   (true, false, false), (true, false, true), (true, true, false), (true, true, true)]

private lemma mem_allTriples3 (p : Bool × Bool × Bool) : p ∈ allTriples3 := by
  rcases p with ⟨p1, p2, p3⟩; cases p1 <;> cases p2 <;> cases p3 <;> decide

private lemma mem_nonzeroTriples3_of_ne (c : Fin 3 → ZMod 2) (hc : c ≠ 0) :
    (decide (c 0 = 1), decide (c 1 = 1), decide (c 2 = 1)) ∈ nonzeroTriples3 := by
  rcases zmod2_eq_zero_or_one (c 0) with h0 | h0 <;>
    rcases zmod2_eq_zero_or_one (c 1) with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one (c 2) with h2 | h2
  · exfalso; exact hc (funext fun i ↦ by fin_cases i <;> assumption)
  all_goals simp [h0, h1, h2, nonzeroTriples3]

private lemma zmod2_fin3_eq_of_decide_eq {a b : Fin 3 → ZMod 2}
    (h : (decide (a 0 = 1), decide (a 1 = 1), decide (a 2 = 1)) =
      (decide (b 0 = 1), decide (b 1 = 1), decide (b 2 = 1))) : a = b := by
  have h0 := congrArg Prod.fst h
  have h1 := congrArg (fun p ↦ p.2.1) h
  have h2 := congrArg (fun p ↦ p.2.2) h
  ext i; fin_cases i
  · rcases zmod2_eq_zero_or_one (a 0) with ha | ha <;>
      rcases zmod2_eq_zero_or_one (b 0) with hb | hb <;> simp_all
  · rcases zmod2_eq_zero_or_one (a 1) with ha | ha <;>
      rcases zmod2_eq_zero_or_one (b 1) with hb | hb <;> simp_all
  · rcases zmod2_eq_zero_or_one (a 2) with ha | ha <;>
      rcases zmod2_eq_zero_or_one (b 2) with hb | hb <;> simp_all

private def vec7Lin2 (x y : Vec7) (p : Bool × Bool) : Vec7 :=
  let s := if p.1 then x else Vec7.zero
  if p.2 then s.add y else s

private def vec7Lin3 (x y z : Vec7) (p : Bool × Bool × Bool) : Vec7 :=
  let s := vec7Lin2 x y (p.1, p.2.1)
  if p.2.2 then s.add z else s

private lemma eval7_vec7Lin2 {K : Type*} [Field K] [Algebra (ZMod 2) K] (α : K)
    (x y : Vec7) (p : Bool × Bool) :
    eval7 α (vec7Lin2 x y p) = b2k p.1 * eval7 α x + b2k p.2 * eval7 α y := by
  rcases p with ⟨p1, p2⟩; cases p1 <;> cases p2 <;> simp [vec7Lin2, eval7_add, eval7_zero, b2k]

private lemma eval7_vec7Lin3 {K : Type*} [Field K] [Algebra (ZMod 2) K] (α : K)
    (x y z : Vec7) (p : Bool × Bool × Bool) :
    eval7 α (vec7Lin3 x y z p) =
      b2k p.1 * eval7 α x + b2k p.2.1 * eval7 α y + b2k p.2.2 * eval7 α z := by
  rcases p with ⟨p1, p2, p3⟩; cases p3 <;> simp [vec7Lin3, eval7_add, eval7_vec7Lin2, b2k]

private def v7a2 : Vec7 := Vec7.gen.mul Vec7.gen
private def v7a4 : Vec7 := v7a2.mul v7a2
private def v7a8 : Vec7 := v7a4.mul v7a4
private def v7a24 : Vec7 := (v7a8.mul v7a8).mul v7a8
private def v7a36 : Vec7 := v7a24.mul (v7a8.mul v7a4)

private lemma eval7_v7a2 : eval7 α7 v7a2 = α7 ^ 2 := by
  simp only [v7a2, eval7_mul α7 α7_pow_seven, eval7_gen]; ring
private lemma eval7_v7a4 : eval7 α7 v7a4 = α7 ^ 4 := by
  simp only [v7a4, eval7_mul α7 α7_pow_seven, eval7_v7a2]; ring
private lemma eval7_v7a8 : eval7 α7 v7a8 = α7 ^ 8 := by
  simp only [v7a8, eval7_mul α7 α7_pow_seven, eval7_v7a4]; ring
private lemma eval7_v7a24 : eval7 α7 v7a24 = α7 ^ 24 := by
  simp only [v7a24, eval7_mul α7 α7_pow_seven, eval7_v7a8]; ring
private lemma eval7_v7a36 : eval7 α7 v7a36 = α7 ^ 36 := by
  simp only [v7a36, eval7_mul α7 α7_pow_seven, eval7_v7a24, eval7_v7a8, eval7_v7a4]; ring

private def clubRank5Check : Bool :=
  allPairs2.all fun a ↦ allPairs2.all fun b ↦
  nonzeroTriples3.all fun c ↦ nonzeroTriples3.all fun d ↦
    let u1 := (vec7Lin2 Vec7.one Vec7.gen a).add (vec7Lin3 Vec7.zero v7a36 v7a24 c)
    let u2 := vec7Lin3 Vec7.one v7a2 v7a8 c
    let v1 := (vec7Lin2 Vec7.one Vec7.gen b).add (vec7Lin3 Vec7.zero v7a36 v7a24 d)
    let v2 := vec7Lin3 Vec7.one v7a2 v7a8 d
    !(u1.mul v2 == v1.mul u2) || (a == b && c == d)

private theorem clubRank5Check_true : clubRank5Check = true := by decide

/-- The $2 \times 5$ matrix over $\mathbb{F}_{2^7}$ from Section 5.2 giving a $2$-club of rank $5$
in $\mathrm{PG}(1, 2^7)$:
$G = \begin{pmatrix} 1 & \alpha & 0 & \alpha^{36} & \alpha^{24} \\
0 & 0 & 1 & \alpha^2 & \alpha^8 \end{pmatrix}$. -/
def clubRank5Matrix {K : Type*} [Field K] (α : K) : Matrix (Fin 2) (Fin 5) K :=
  !![1, α, 0, α ^ 36, α ^ 24; 0, 0, 1, α ^ 2, α ^ 8]

private lemma clubRank5_G1_inj :
    Function.Injective (QMatroid.matrixToLinearMap (ZMod 2)
      (!![1, α7] : Matrix (Fin 1) (Fin 2) GF128)) := by
  have hchk : (allPairs2.all fun a ↦ allPairs2.all fun b ↦
      !(vec7Lin2 Vec7.one Vec7.gen a == vec7Lin2 Vec7.one Vec7.gen b) || (a == b)) = true := by
    decide
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq,
    beq_eq_false_iff_ne] at hchk
  intro a b hab
  have h0 := congrFun hab 0
  simp only [QMatroid.matrixToLinearMap_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, zmod2_toBool_mul] at h0
  have hv := eval7_injective α7 α7_pow_seven (by
    simpa [eval7_vec7Lin2, eval7_one, eval7_gen] using h0 :
    eval7 α7 (vec7Lin2 Vec7.one Vec7.gen (decide (a 0 = 1), decide (a 1 = 1))) =
      eval7 α7 (vec7Lin2 Vec7.one Vec7.gen (decide (b 0 = 1), decide (b 1 = 1))))
  rcases hchk _ (mem_allPairs2 _) _ (mem_allPairs2 _) with hne | hp
  · exact absurd hv hne
  · exact zmod2_fin2_eq_of_decide_eq hp

private lemma clubRank5_G2_inj :
    Function.Injective (QMatroid.matrixToLinearMap (ZMod 2)
      (!![1, α7 ^ 2, α7 ^ 8] : Matrix (Fin 1) (Fin 3) GF128)) := by
  have hchk : (allTriples3.all fun a ↦ allTriples3.all fun b ↦
      !(vec7Lin3 Vec7.one v7a2 v7a8 a == vec7Lin3 Vec7.one v7a2 v7a8 b) || (a == b)) = true := by
    decide
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq,
    beq_eq_false_iff_ne] at hchk
  intro a b hab
  have h0 := congrFun hab 0
  simp only [QMatroid.matrixToLinearMap_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, zmod2_toBool_mul] at h0
  have hv := eval7_injective α7 α7_pow_seven (by
    simpa [eval7_vec7Lin3, eval7_one, eval7_v7a2, eval7_v7a8] using h0 :
    eval7 α7 (vec7Lin3 Vec7.one v7a2 v7a8 (decide (a 0 = 1), decide (a 1 = 1), decide (a 2 = 1))) =
      eval7 α7 (vec7Lin3 Vec7.one v7a2 v7a8
        (decide (b 0 = 1), decide (b 1 = 1), decide (b 2 = 1))))
  rcases hchk _ (mem_allTriples3 _) _ (mem_allTriples3 _) with hne | hp
  · exact absurd hv hne
  · exact zmod2_fin3_eq_of_decide_eq hp

private lemma clubRank5Matrix_eq_fromBlocks {K : Type*} [Field K] (α : K) :
    clubRank5Matrix α =
      (Matrix.fromBlocks (!![1, α] : Matrix (Fin 1) (Fin 2) K)
        (!![0, α ^ 36, α ^ 24] : Matrix (Fin 1) (Fin 3) K) 0
        (!![1, α ^ 2, α ^ 8] : Matrix (Fin 1) (Fin 3) K)).reindex
        finSumFinEquiv finSumFinEquiv := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Section 5.2 final construction on `GF128`: the column $q$-system of `clubRank5Matrix α7`
is a $2$-club of rank $5$ in $\mathrm{PG}(1, 2^7)$. -/
theorem clubRank5_isIClub_GF128 :
    IsIClub GF128 2 5 (matrixSystem (ZMod 2) (clubRank5Matrix α7)) := by
  rw [clubRank5Matrix_eq_fromBlocks α7]
  refine (blockMatrix_represents_and_isIClub_iff (by decide)
    (!![1, α7] : Matrix (Fin 1) (Fin 2) GF128)
    (!![1, α7 ^ 2, α7 ^ 8] : Matrix (Fin 1) (Fin 3) GF128)
    (!![0, α7 ^ 36, α7 ^ 24] : Matrix (Fin 1) (Fin 3) GF128)
    clubRank5_G1_inj clubRank5_G2_inj).2.mpr ?_
  intro a b c d hc hd heq
  let pa := (decide (a 0 = 1), decide (a 1 = 1))
  let pb := (decide (b 0 = 1), decide (b 1 = 1))
  let pc := (decide (c 0 = 1), decide (c 1 = 1), decide (c 2 = 1))
  let pd := (decide (d 0 = 1), decide (d 1 = 1), decide (d 2 = 1))
  have hchk := clubRank5Check_true
  simp only [clubRank5Check, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_true, beq_iff_eq, beq_eq_false_iff_ne] at hchk
  have hspec := hchk pa (mem_allPairs2 pa) pb (mem_allPairs2 pb)
    pc (mem_nonzeroTriples3_of_ne c hc) pd (mem_nonzeroTriples3_of_ne d hd)
  have hmul_eq :
      ((vec7Lin2 Vec7.one Vec7.gen pa).add (vec7Lin3 Vec7.zero v7a36 v7a24 pc)).mul
        (vec7Lin3 Vec7.one v7a2 v7a8 pd) =
      ((vec7Lin2 Vec7.one Vec7.gen pb).add (vec7Lin3 Vec7.zero v7a36 v7a24 pd)).mul
        (vec7Lin3 Vec7.one v7a2 v7a8 pc) := eval7_injective α7 α7_pow_seven (by
    simp only [eval7_mul α7 α7_pow_seven, eval7_add, eval7_vec7Lin2, eval7_vec7Lin3,
      eval7_one, eval7_zero, eval7_gen, eval7_v7a2, eval7_v7a8, eval7_v7a24, eval7_v7a36,
      mul_one, mul_zero, zero_add]
    simpa [QMatroid.matrixToLinearMap_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Fin.sum_univ_three, zmod2_toBool_mul, pa, pb, pc, pd] using heq)
  rcases hspec with hne | ⟨hpab, hpcd⟩
  · exact absurd hmul_eq hne
  · exact ⟨zmod2_fin2_eq_of_decide_eq hpab, zmod2_fin3_eq_of_decide_eq hpcd⟩

/-- Section 5.2 final construction on `GF128`: `clubRank5Matrix α7` represents
$U_{1,2}(2) \square U_{1,3}(2)$. -/
theorem clubRank5_represents_GF128 :
    (QMatroid.ofMatrix (ZMod 2) (clubRank5Matrix α7)).IsEquiv
      (freeProduct (QMatroid.uniform (ZMod 2) (Fin 2 → ZMod 2) 1)
        (QMatroid.uniform (ZMod 2) (Fin 3 → ZMod 2) 1)) := by
  have hclub := clubRank5_isIClub_GF128
  rw [clubRank5Matrix_eq_fromBlocks α7] at hclub ⊢
  exact (blockMatrix_represents_and_isIClub_iff (by decide)
    (!![1, α7] : Matrix (Fin 1) (Fin 2) GF128)
    (!![1, α7 ^ 2, α7 ^ 8] : Matrix (Fin 1) (Fin 3) GF128)
    (!![0, α7 ^ 36, α7 ^ 24] : Matrix (Fin 1) (Fin 3) GF128)
    clubRank5_G1_inj clubRank5_G2_inj).1.mpr hclub

/-- Section 5.2 final construction over any field `K` containing a root $\alpha$ of
$X^7 + X + 1$: `clubRank5Matrix α` represents $U_{1,2}(2) \square U_{1,3}(2)$. -/
theorem clubRank5_represents {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (α : K) (hα : α ^ 7 + α + 1 = 0) :
    (QMatroid.ofMatrix (ZMod 2) (clubRank5Matrix α)).IsEquiv
      (freeProduct (QMatroid.uniform (ZMod 2) (Fin 2 → ZMod 2) 1)
        (QMatroid.uniform (ZMod 2) (Fin 3 → ZMod 2) 1)) := by
  let σ := liftGF128 α hα
  have hmap : (clubRank5Matrix α7).map σ = clubRank5Matrix α := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [clubRank5Matrix, σ, liftGF128_α7, map_pow, map_one, map_zero]
  rw [← hmap, QMatroid.ofMatrix_map_algHom]; exact clubRank5_represents_GF128

/-- Section 5.2 final construction over any field `K` containing a root $\alpha$ of
$X^7 + X + 1$: the column $q$-system of `clubRank5Matrix α` is a $2$-club of rank $5$. -/
theorem clubRank5_isIClub {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (α : K) (hα : α ^ 7 + α + 1 = 0) :
    IsIClub K 2 5 (matrixSystem (ZMod 2) (clubRank5Matrix α)) := by
  let σ := liftGF128 α hα
  have hmap : (clubRank5Matrix α7).map σ = clubRank5Matrix α := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [clubRank5Matrix, σ, liftGF128_α7, map_pow, map_one, map_zero]
  rw [← hmap]; exact isIClub_matrixSystem_map_algHom σ (clubRank5Matrix α7) clubRank5_isIClub_GF128

/-- Section 5.2 final construction, cyclic-flat characterization: the cyclic flats of $M[G]$ are
$\mathbf{0}$, $\mathbb{F}_2^2 \oplus \mathbf{0}$, and $\mathbb{F}_2^5$, with ranks $0$, $1$, $2$. -/
theorem clubRank5_isCyclicFlat_iff {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (α : K) (hα : α ^ 7 + α + 1 = 0) :
    (∀ Z : Submodule (ZMod 2) (Fin 5 → ZMod 2),
      (QMatroid.ofMatrix (ZMod 2) (clubRank5Matrix α)).IsCyclicFlat Z ↔
        Z = ⊥ ∨ Z = finLeftSubmodule 2 3 ∨ Z = ⊤) ∧
    (QMatroid.ofMatrix (ZMod 2) (clubRank5Matrix α)).rk ⊥ = 0 ∧
    (QMatroid.ofMatrix (ZMod 2) (clubRank5Matrix α)).rk (finLeftSubmodule 2 3) = 1 ∧
    (QMatroid.ofMatrix (ZMod 2) (clubRank5Matrix α)).rk ⊤ = 2 := by
  let σ := liftGF128 α hα
  have hmap : (clubRank5Matrix α7).map σ = clubRank5Matrix α := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [clubRank5Matrix, σ, liftGF128_α7, map_pow, map_one, map_zero]
  rw [← hmap, QMatroid.ofMatrix_map_algHom]
  have hrep := clubRank5_represents_GF128
  rw [clubRank5Matrix_eq_fromBlocks α7] at hrep ⊢
  obtain ⟨hcf, hrk1, hrk2⟩ := ofMatrix_block_isCyclicFlat_iff (by decide) (by decide)
    (!![1, α7] : Matrix (Fin 1) (Fin 2) GF128)
    (!![1, α7 ^ 2, α7 ^ 8] : Matrix (Fin 1) (Fin 3) GF128)
    (!![0, α7 ^ 36, α7 ^ 24] : Matrix (Fin 1) (Fin 3) GF128) clubRank5_G1_inj hrep
  exact ⟨hcf, QMatroid.rk_bot _, hrk1, by rw [QMatroid.rk_top, hrk2]⟩

end Section52Club

end

end

end Papers.arxiv_2412_13025
