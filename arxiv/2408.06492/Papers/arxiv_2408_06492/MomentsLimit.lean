module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Lvov, "A random walk on the category
   of finite abelian $p$-groups", arXiv:2408.06492v1, https://arxiv.org/abs/2408.06492v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_06492.Defs
public import Papers.arxiv_2408_06492.FourierTransform
public import Papers.arxiv_2408_06492.GoursatCounting
public import Papers.arxiv_2408_06492.HilbertSpaces
public import Papers.arxiv_2408_06492.MatrixMainRelation
public import Papers.arxiv_2408_06492.Operators
public import Papers.arxiv_2408_06492.Reversibility
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Moments Limit, Normalization, and Linear Moment Operators

Exact moment-ratio formulas for $d^{*k}(G, B \times \mathbb{Z}_p^k)$ and
$d^k(\mathbb{Z}_p^k \times B, G)$, the $k \to \infty$ convergence of
$d^k(\mathbb{Z}_p^k \times B, \cdot)$ to $\mathbf{Moment}(B)$ pointwise, in $L^1(X_0)$, and in
$L^2(X_0, \mu_0)^*$, total mass $\sum_{G \in X_0} \mathbf{Moment}(B)(G) = 1$, the
Friedman–Washington limit for Haar-random $n \times n$ matrices over $\mathbb{Z}_p$, the
Curious Formula on $X_0$, and the linear moment and $\delta_0$ operators on finitely supported
measures from Sections 1.1, 4.1–4.2, and 5 of Nikita Lvov, *A Random Walk on the Category of
Finite Abelian $p$-groups* (`arXiv:2408.06492v1`), proved under standard Lean axioms.

## Main declarations

* **Exact moment formulas**:
  `Papers.arxiv_2408_06492.probDkStar_trivial_eq_sum_injCard`,
  `Papers.arxiv_2408_06492.probDk_trivial_eq_sum_injCard`.
* **Pointwise convergence, normalization, and Friedman–Washington**:
  `Papers.arxiv_2408_06492.tendsto_probDk_trivial_pointwise`,
  `Papers.arxiv_2408_06492.hasSum_momentMeasure_one`,
  `Papers.arxiv_2408_06492.tsum_momentMeasure_eq_one`,
  `Papers.arxiv_2408_06492.hasSum_mu0_mul_injCard`,
  `Papers.arxiv_2408_06492.friedman_washington`.
* **Curious Formula on `X0 p`**:
  `Papers.arxiv_2408_06492.hasSum_curiousFormula_X0`,
  `Papers.arxiv_2408_06492.curiousFormula_X0_tsum_eq`.
* **$L^1$ and $L^2^*$ convergence**:
  `Papers.arxiv_2408_06492.probDkTrivialL1`,
  `Papers.arxiv_2408_06492.momentMeasureL1`,
  `Papers.arxiv_2408_06492.tendsto_probDk_trivial_L1_tsum`,
  `Papers.arxiv_2408_06492.tendsto_probDkTrivialL1`,
  `Papers.arxiv_2408_06492.summable_momentMeasure_sq_div`,
  `Papers.arxiv_2408_06492.probDkTrivialL2`,
  `Papers.arxiv_2408_06492.momentMeasureL2`,
  `Papers.arxiv_2408_06492.tendsto_probDkTrivialL2`,
  `Papers.arxiv_2408_06492.dualMeasureL2ToL1CLM_momentMeasureL2`.
* **Linear moment and $\delta_0$ operators**:
  `Papers.arxiv_2408_06492.momentOpL1`,
  `Papers.arxiv_2408_06492.momentOpL2`,
  `Papers.arxiv_2408_06492.linearIndependent_momentMeasureL2`,
  `Papers.arxiv_2408_06492.smallDelta0Linear`,
  `Papers.arxiv_2408_06492.smallDelta0Linear_single_apply`.

## Source correspondence

Corresponds to `arXiv:2408.06492v1`:
* Section 1.1.
* Section 4.1.
* Section 4.2 (linear moment operators and $\delta_0$ on finitely supported measures).
* Section 5.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_06492

open Filter Function Matrix MeasureTheory PaperLib Set TopologicalSpace
open scoped ENNReal NNReal Pointwise Topology

/-! ### 1. Exact Moment-Ratio Formula -/

section ExactMomentFormula

private def addSubgroupCongr {G : Type*} [AddCommGroup G] {H K : AddSubgroup G} (h : H = K) :
    H ≃+ K where
  toFun x := ⟨x.1, h ▸ x.2⟩
  invFun x := ⟨x.1, h.symm ▸ x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private lemma ker_comp_mk'_eq_range {A B C : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] (α : A →+ B) (f : (B ⧸ α.range) →+ C) (hf : Injective f) :
    (f.comp (QuotientAddGroup.mk' α.range)).ker = α.range := by
  ext x
  simp only [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply]
  exact ⟨fun hx ↦ (QuotientAddGroup.eq_zero_iff x).mp ((injective_iff_map_eq_zero f).mp hf _ hx),
    fun hx ↦ by rw [(QuotientAddGroup.eq_zero_iff x).mpr hx, map_zero]⟩

private noncomputable def sigmaInjQuotToKer {p k : ℕ} [Fact p.Prime] (G B : X0 p)
    (p_pair : Σ α : {α : Group0 B →+ Group0 G // Injective α},
      {f : (Group0 G ⧸ α.1.range) →+ (Fin k → QpModZp p) // Injective f}) :
    {φ : Group0 G →+ (Fin k → QpModZp p) // Nonempty (↥φ.ker ≃+ Group0 B)} ×
      (Group0 B ≃+ Group0 B) :=
  let φ : Group0 G →+ (Fin k → QpModZp p) :=
    p_pair.2.1.comp (QuotientAddGroup.mk' p_pair.1.1.range)
  let eα : Group0 B ≃+ ↥φ.ker :=
    (AddMonoidHom.ofInjective p_pair.1.2).trans
      (addSubgroupCongr (ker_comp_mk'_eq_range p_pair.1.1 p_pair.2.1 p_pair.2.2).symm)
  have hex : Nonempty (↥φ.ker ≃+ Group0 B) := ⟨eα.symm⟩
  (⟨φ, hex⟩, eα.trans (Classical.choice hex))

private noncomputable def kerToSigmaInjQuot {p k : ℕ} [Fact p.Prime] (G B : X0 p)
    (q_pair : {φ : Group0 G →+ (Fin k → QpModZp p) // Nonempty (↥φ.ker ≃+ Group0 B)} ×
      (Group0 B ≃+ Group0 B)) :
    Σ α : {α : Group0 B →+ Group0 G // Injective α},
      {f : (Group0 G ⧸ α.1.range) →+ (Fin k → QpModZp p) // Injective f} :=
  let φ := q_pair.1.1
  let e₀ : ↥φ.ker ≃+ Group0 B := Classical.choice q_pair.1.2
  let eα : Group0 B ≃+ ↥φ.ker := q_pair.2.trans e₀.symm
  let α : Group0 B →+ Group0 G := φ.ker.subtype.comp eα.toAddMonoidHom
  have hα : Injective α := Subtype.val_injective.comp eα.injective
  have hrange : α.range = φ.ker := by
    ext x
    simp only [α, AddMonoidHom.mem_range, AddMonoidHom.comp_apply, AddSubgroup.coe_subtype,
      AddEquiv.coe_toAddMonoidHom]
    exact ⟨fun ⟨b, hb⟩ ↦ hb ▸ (eα b).2, fun hx ↦ ⟨eα.symm ⟨x, hx⟩, by simp⟩⟩
  let f : (Group0 G ⧸ α.range) →+ (Fin k → QpModZp p) :=
    QuotientAddGroup.lift α.range φ fun x hx ↦ hrange ▸ hx
  have hf : Injective f := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    rw [QuotientAddGroup.lift_mk] at hq
    exact (QuotientAddGroup.eq_zero_iff x).mpr (hrange.symm ▸ hq)
  ⟨⟨α, hα⟩, ⟨f, hf⟩⟩

private lemma fst_kerToSigmaInjQuot_sigmaInjQuotToKer {p k : ℕ} [Fact p.Prime] (G B : X0 p)
    (p_pair : Σ α : {α : Group0 B →+ Group0 G // Injective α},
      {f : (Group0 G ⧸ α.1.range) →+ (Fin k → QpModZp p) // Injective f}) :
    (kerToSigmaInjQuot G B (sigmaInjQuotToKer G B p_pair)).1 = p_pair.1 := by
  refine Subtype.ext (AddMonoidHom.ext fun b ↦ ?_)
  dsimp only [kerToSigmaInjQuot, sigmaInjQuotToKer]
  exact congrArg Subtype.val (AddEquiv.symm_apply_apply _ _)

private lemma right_inv_snd_aux {p k : ℕ} [Fact p.Prime] {G B : X0 p}
    (φ ψ : Group0 G →+ (Fin k → QpModZp p)) (hψ : ψ = φ)
    (hex : Nonempty (↥φ.ker ≃+ Group0 B)) (hex' : Nonempty (↥ψ.ker ≃+ Group0 B))
    (σ : Group0 B ≃+ Group0 B)
    (α : Group0 B →+ Group0 G) (hα : Injective α)
    (hα_apply : ∀ b, α b = φ.ker.subtype ((σ.trans (Classical.choice hex).symm) b))
    (hker' : ψ.ker = α.range) (b : Group0 B) :
    Classical.choice hex'
      (((AddMonoidHom.ofInjective hα).trans (addSubgroupCongr hker'.symm)) b) = σ b := by
  subst hψ
  have heq : ((AddMonoidHom.ofInjective hα).trans (addSubgroupCongr hker'.symm)) b =
      (Classical.choice hex).symm (σ b) := Subtype.ext (hα_apply b)
  rw [heq]
  exact AddEquiv.apply_symm_apply _ (σ b)

private lemma sigma_ext_of_fst_eq {α : Type*} {β : α → Type*} {x y : Σ a, β a}
    (h1 : x.1 = y.1) (h2 : h1 ▸ x.2 = y.2) : x = y := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨a', b'⟩
  dsimp only at h1 h2
  subst h1
  subst h2
  rfl

private noncomputable def kerEquivSigmaInjQuot {p k : ℕ} [Fact p.Prime] (G B : X0 p) :
    (Σ α : {α : Group0 B →+ Group0 G // Injective α},
      {f : (Group0 G ⧸ α.1.range) →+ (Fin k → QpModZp p) // Injective f}) ≃
    {φ : Group0 G →+ (Fin k → QpModZp p) // Nonempty (↥φ.ker ≃+ Group0 B)} ×
      (Group0 B ≃+ Group0 B) where
  toFun := sigmaInjQuotToKer G B
  invFun := kerToSigmaInjQuot G B
  left_inv p_pair := by
    rcases p_pair with ⟨α, f⟩
    have h1 := fst_kerToSigmaInjQuot_sigmaInjQuotToKer G B ⟨α, f⟩
    refine sigma_ext_of_fst_eq h1 ?_
    generalize hq : kerToSigmaInjQuot G B (sigmaInjQuotToKer G B ⟨α, f⟩) = r at h1 ⊢
    rcases r with ⟨α', f'⟩
    dsimp only at h1 ⊢
    subst h1
    refine Subtype.ext (AddMonoidHom.ext fun q ↦ ?_)
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    have hval := congrArg (fun r : Σ α₀ : {α₀ : Group0 B →+ Group0 G // Injective α₀},
        {g : (Group0 G ⧸ α₀.1.range) →+ (Fin k → QpModZp p) // Injective g} ↦
      r.2.1 (QuotientAddGroup.mk' r.1.1.range x)) hq
    exact hval.symm
  right_inv q_pair := by
    rcases q_pair with ⟨⟨φ, hex⟩, σ⟩
    let e₀ : ↥φ.ker ≃+ Group0 B := Classical.choice hex
    let eα : Group0 B ≃+ ↥φ.ker := σ.trans e₀.symm
    let α : Group0 B →+ Group0 G := φ.ker.subtype.comp eα.toAddMonoidHom
    have hrange : α.range = φ.ker := by
      ext x
      simp only [α, AddMonoidHom.mem_range, AddMonoidHom.comp_apply, AddSubgroup.coe_subtype,
        AddEquiv.coe_toAddMonoidHom]
      exact ⟨fun ⟨b, hb⟩ ↦ hb ▸ (eα b).2, fun hx ↦ ⟨eα.symm ⟨x, hx⟩, by simp⟩⟩
    refine Prod.ext (Subtype.ext (AddMonoidHom.ext fun _ ↦ rfl)) (AddEquiv.ext fun b ↦ ?_)
    unfold sigmaInjQuotToKer kerToSigmaInjQuot
    dsimp only
    exact right_inv_snd_aux φ _ (AddMonoidHom.ext fun _ ↦ rfl) hex _ σ _ _
      (fun _ ↦ rfl) hrange.symm b

private lemma finite_injHom_qpModZp {p k : ℕ} [Fact p.Prime] {Q : Type*} [AddCommGroup Q]
    [Finite Q] (hQ : IsAddPGroup p Q) :
    Finite {f : Q →+ (Fin k → QpModZp p) // Injective f} := by
  have hp : p.Prime := Fact.out
  have hcard1 : Nat.card (Q →+ QpModZp p) ≠ 0 := by
    rw [natCard_addMonoidHom_qpModZp Q hQ]
    exact Nat.card_ne_zero.mpr ⟨⟨0⟩, ‹Finite Q›⟩
  have : Finite (Q →+ QpModZp p) := Nat.finite_of_card_ne_zero hcard1
  let e : (Q →+ (Fin k → QpModZp p)) ≃ (Fin k → (Q →+ QpModZp p)) :=
    { toFun := fun f i ↦
        { toFun := fun q ↦ f q i, map_zero' := by simp, map_add' := fun a b ↦ by simp }
      invFun := fun h ↦
        { toFun := fun q i ↦ h i q
          map_zero' := funext fun i ↦ map_zero (h i)
          map_add' := fun a b ↦ funext fun i ↦ map_add (h i) a b }
      left_inv := fun _ ↦ AddMonoidHom.ext fun _ ↦ rfl
      right_inv := fun _ ↦ funext fun _ ↦ AddMonoidHom.ext fun _ ↦ rfl }
  have : Finite (Q →+ (Fin k → QpModZp p)) := Finite.of_equiv _ e.symm
  exact Subtype.finite

/-- Exact moment-ratio decomposition for $d^{*k}(G, B \times \mathbb{Z}_p^k)$
(`\label{limiteqmoment}`, L3874–3917). -/
theorem probDkStar_trivial_eq_sum_injCard {p k : ℕ} [Fact p.Prime] (G B : X0 p) :
    probDkStar p k G ⟨B⟩ =
      (1 / ((Nat.card (Group0 B ≃+ Group0 B) : ℝ) * (Nat.card (Group0 B) : ℝ) ^ k)) *
        ∑' α : {α : Group0 B →+ Group0 G // Injective α},
          (Nat.card {f : (Group0 G ⧸ α.1.range) →+ (Fin k → QpModZp p) // Injective f} : ℝ) /
            (Nat.card (Group0 G ⧸ α.1.range) : ℝ) ^ k := by
  classical
  have hp : p.Prime := Fact.out
  have hfin_hom : Finite (Group0 B →+ Group0 G) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let _ : Fintype {α : Group0 B →+ Group0 G // Injective α} := Fintype.ofFinite _
  have : ∀ α : {α : Group0 B →+ Group0 G // Injective α},
      Finite {f : (Group0 G ⧸ α.1.range) →+ (Fin k → QpModZp p) // Injective f} := fun α ↦ by
    have : Finite (Group0 G ⧸ α.1.range) :=
      Finite.of_surjective _ QuotientAddGroup.mk_surjective
    exact finite_injHom_qpModZp fun q ↦ by
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
      obtain ⟨m, hm⟩ := isAddPGroup_group0 G x
      exact ⟨m, by rw [← QuotientAddGroup.mk_nsmul, hm, QuotientAddGroup.mk_zero]⟩
  let eLin := padicLinearEquivAddMonoidHom (p := p) (B := Fin k → QpModZp p)
    (isAddPGroup_group0 G)
  have hcard_lin :
      Nat.card {φ : Group0 G →ₗ[ℤ_[p]] (Fin k → QpModZp p) //
        Nonempty (↥(LinearMap.ker φ) ≃+ Group0 B)} =
      Nat.card {φ : Group0 G →+ (Fin k → QpModZp p) // Nonempty (↥φ.ker ≃+ Group0 B)} :=
    Nat.card_congr (Equiv.subtypeEquiv eLin.toEquiv fun φ ↦ by
      have hker : (LinearMap.ker φ).toAddSubgroup = (eLin φ).ker := by
        ext x; simp [eLin, padicLinearEquivAddMonoidHom_apply]
      change Nonempty (↥(LinearMap.ker φ).toAddSubgroup ≃+ Group0 B) ↔
        Nonempty (↥(eLin φ).ker ≃+ Group0 B)
      rw [← hker])
  have hcard_prod :
      Nat.card {φ : Group0 G →+ (Fin k → QpModZp p) // Nonempty (↥φ.ker ≃+ Group0 B)} *
        Nat.card (Group0 B ≃+ Group0 B) =
      ∑ α : {α : Group0 B →+ Group0 G // Injective α},
        Nat.card {f : (Group0 G ⧸ α.1.range) →+ (Fin k → QpModZp p) // Injective f} := by
    rw [← Nat.card_prod, ← Nat.card_congr (kerEquivSigmaInjQuot G B), Nat.card_sigma]
  have haut_ne : (Nat.card (Group0 B ≃+ Group0 B) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (AddCommGroup.natCard_addAut_pos (Group0 B)).ne'
  have hcard_quot : ∀ α : {α : Group0 B →+ Group0 G // Injective α},
      (Nat.card (Group0 G) : ℝ) ^ k =
        (Nat.card (Group0 B) : ℝ) ^ k * (Nat.card (Group0 G ⧸ α.1.range) : ℝ) ^ k := fun α ↦ by
    have hidx : Nat.card (Group0 G ⧸ α.1.range) * Nat.card (Group0 B) = Nat.card (Group0 G) := by
      rw [Nat.card_congr (AddMonoidHom.ofInjective α.2).toEquiv, ← AddSubgroup.index_eq_card]
      exact α.1.range.index_mul_card
    have hreal : (Nat.card (Group0 G) : ℝ) =
        (Nat.card (Group0 B) : ℝ) * (Nat.card (Group0 G ⧸ α.1.range) : ℝ) := by
      have hcast : (Nat.card (Group0 G ⧸ α.1.range) : ℝ) * (Nat.card (Group0 B) : ℝ) =
          (Nat.card (Group0 G) : ℝ) := by exact_mod_cast hidx
      linarith
    rw [hreal, mul_pow]
  rw [probDkStar_eq_card_ker_div, hcard_lin, tsum_fintype]
  have hsum_real :
      (Nat.card {φ : Group0 G →+ (Fin k → QpModZp p) // Nonempty (↥φ.ker ≃+ Group0 B)} : ℝ) =
        (∑ α : {α : Group0 B →+ Group0 G // Injective α},
          (Nat.card {f : (Group0 G ⧸ α.1.range) →+ (Fin k → QpModZp p) // Injective f} : ℝ)) /
          (Nat.card (Group0 B ≃+ Group0 B) : ℝ) := by
    rw [eq_div_iff haut_ne, ← Nat.cast_mul, hcard_prod, Nat.cast_sum]
  rw [hsum_real, div_div, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [hcard_quot α]
  ring

/-- Exact moment-ratio formula for $d^k(\mathbb{Z}_p^k \times B, G)$ (`\label{limiteqmoment}`,
L3926–3929). -/
theorem probDk_trivial_eq_sum_injCard {p k : ℕ} [Fact p.Prime] (B G : X0 p) :
    probDk p k ⟨B⟩ G =
      (mu0 p G / ck p k) *
        ∑' α : {α : Group0 B →+ Group0 G // Injective α},
          (Nat.card {f : (Group0 G ⧸ α.1.range) →+ (Fin k → QpModZp p) // Injective f} : ℝ) /
            (Nat.card (Group0 G ⧸ α.1.range) : ℝ) ^ k := by
  have hp : p.Prime := Fact.out
  have hrev := kgeneralselfadjtheorem G (⟨B⟩ : Xk p k)
  rw [muk_apply, probDkStar_trivial_eq_sum_injCard G B] at hrev
  have hck_ne : ck p k ≠ 0 := (ck_pos hp k).ne'
  have hden_ne :
      (Nat.card (Group0 B) : ℝ) ^ k * (Nat.card (Group0 B ≃+ Group0 B) : ℝ) ≠ 0 := by
    have hB : (0 : ℝ) < (Nat.card (Group0 B) : ℝ) := by
      rw [natCard_group0 hp, Nat.cast_pow]; exact pow_pos (Nat.cast_pos.mpr hp.pos) _
    have haut : (0 : ℝ) < (Nat.card (Group0 B ≃+ Group0 B) : ℝ) :=
      Nat.cast_pos.mpr (AddCommGroup.natCard_addAut_pos _)
    exact mul_ne_zero (pow_pos hB k).ne' haut.ne'
  have hmul :
      (ck p k / ((Nat.card (Group0 B) : ℝ) ^ k * (Nat.card (Group0 B ≃+ Group0 B) : ℝ))) *
        probDk p k ⟨B⟩ G =
      (ck p k / ((Nat.card (Group0 B) : ℝ) ^ k * (Nat.card (Group0 B ≃+ Group0 B) : ℝ))) *
        ((mu0 p G / ck p k) *
          ∑' α : {α : Group0 B →+ Group0 G // Injective α},
            (Nat.card {f : (Group0 G ⧸ α.1.range) →+ (Fin k → QpModZp p) // Injective f} : ℝ) /
              (Nat.card (Group0 G ⧸ α.1.range) : ℝ) ^ k) := by
    rw [← hrev]
    have hcomm :
        (Nat.card (Group0 B ≃+ Group0 B) : ℝ) * (Nat.card (Group0 B) : ℝ) ^ k =
          (Nat.card (Group0 B) : ℝ) ^ k * (Nat.card (Group0 B ≃+ Group0 B) : ℝ) := mul_comm _ _
    rw [hcomm]
    let S := ∑' α : {α : Group0 B →+ Group0 G // Injective α},
      (Nat.card {f : (Group0 G ⧸ α.1.range) →+ (Fin k → QpModZp p) // Injective f} : ℝ) /
        (Nat.card (Group0 G ⧸ α.1.range) : ℝ) ^ k
    let D := (Nat.card (Group0 B) : ℝ) ^ k * (Nat.card (Group0 B ≃+ Group0 B) : ℝ)
    change mu0 p G * (1 / D * S) = (ck p k / D) * ((mu0 p G / ck p k) * S)
    rw [one_div, div_eq_mul_inv, div_eq_mul_inv]
    have hck_inv : ck p k * (ck p k)⁻¹ = 1 := mul_inv_cancel₀ hck_ne
    calc mu0 p G * (D⁻¹ * S)
        = (ck p k * (ck p k)⁻¹) * (mu0 p G * (D⁻¹ * S)) := by rw [hck_inv, one_mul]
      _ = (ck p k * D⁻¹) * ((mu0 p G * (ck p k)⁻¹) * S) := by ring
  exact mul_left_cancel₀ (div_ne_zero hck_ne hden_ne) hmul

end ExactMomentFormula

/-! ### 2. Pointwise Limit, Moment Normalization, and Friedman–Washington -/

section PointwiseLimitAndNormalization

private lemma injCard_div_pow_le_one {p : ℕ} [Fact p.Prime] {Q : Type*} [AddCommGroup Q]
    [Finite Q] (hQ : IsAddPGroup p Q) (k : ℕ) :
    (Nat.card {f : Q →+ (Fin k → QpModZp p) // Injective f} : ℝ) / (Nat.card Q : ℝ) ^ k ≤ 1 := by
  have hpos : (0 : ℝ) < (Nat.card Q : ℝ) ^ k :=
    pow_pos (Nat.cast_pos.mpr (Nat.card_pos_iff.mpr ⟨⟨0⟩, ‹Finite Q›⟩)) k
  rw [div_le_one hpos]
  let e : (Q →+ (Fin k → QpModZp p)) ≃ (Fin k → (Q →+ QpModZp p)) :=
    { toFun := fun f i ↦
        { toFun := fun q ↦ f q i, map_zero' := by simp, map_add' := fun a b ↦ by simp }
      invFun := fun h ↦
        { toFun := fun q i ↦ h i q
          map_zero' := funext fun i ↦ map_zero (h i)
          map_add' := fun a b ↦ funext fun i ↦ map_add (h i) a b }
      left_inv := fun _ ↦ AddMonoidHom.ext fun _ ↦ rfl
      right_inv := fun _ ↦ funext fun _ ↦ AddMonoidHom.ext fun _ ↦ rfl }
  have hcard1 : Nat.card (Q →+ QpModZp p) = Nat.card Q := natCard_addMonoidHom_qpModZp Q hQ
  have hfin1 : Finite (Q →+ QpModZp p) :=
    Nat.finite_of_card_ne_zero (hcard1 ▸ (Nat.card_pos_iff.mpr ⟨⟨0⟩, ‹Finite Q›⟩).ne')
  have hfin_hom : Finite (Q →+ (Fin k → QpModZp p)) := Finite.of_equiv _ e.symm
  have hcard_hom : Nat.card (Q →+ (Fin k → QpModZp p)) = (Nat.card Q) ^ k := by
    rw [Nat.card_congr e, Nat.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      hcard1]
  have hle : Nat.card {f : Q →+ (Fin k → QpModZp p) // Injective f} ≤
      Nat.card (Q →+ (Fin k → QpModZp p)) :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  exact_mod_cast hcard_hom ▸ hle

private lemma injCard_div_pow_mono {p : ℕ} [Fact p.Prime] {Q : Type*} [AddCommGroup Q]
    [Finite Q] (hQ : IsAddPGroup p Q) :
    Monotone fun k : ℕ ↦
      (Nat.card {f : Q →+ (Fin k → QpModZp p) // Injective f} : ℝ) / (Nat.card Q : ℝ) ^ k := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  have hcard1 : Nat.card (Q →+ QpModZp p) = Nat.card Q := natCard_addMonoidHom_qpModZp Q hQ
  have hposQ : (0 : ℝ) < (Nat.card Q : ℝ) :=
    Nat.cast_pos.mpr (Nat.card_pos_iff.mpr ⟨⟨0⟩, ‹Finite Q›⟩)
  have hfin1 : Finite (Q →+ QpModZp p) :=
    Nat.finite_of_card_ne_zero (hcard1 ▸ (Nat.card_pos_iff.mpr ⟨⟨0⟩, ‹Finite Q›⟩).ne')
  have hfin_inj : Finite {f : Q →+ (Fin k → QpModZp p) // Injective f} := finite_injHom_qpModZp hQ
  have hfin_inj' : Finite {f : Q →+ (Fin (k + 1) → QpModZp p) // Injective f} :=
    finite_injHom_qpModZp hQ
  let extMap : {f : Q →+ (Fin k → QpModZp p) // Injective f} × (Q →+ QpModZp p) →
      {f : Q →+ (Fin (k + 1) → QpModZp p) // Injective f} := fun ⟨⟨f, hf⟩, g⟩ ↦
    ⟨{ toFun := fun q ↦ Fin.snoc (f q) (g q)
       map_zero' := by ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
       map_add' := fun a b ↦ by ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp },
      fun a b h ↦ hf (funext fun j ↦ by
        have hj := congr_fun h j.castSucc
        simpa only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, Fin.snoc_castSucc] using hj)⟩
  have hext_inj : Injective extMap := by
    rintro ⟨⟨f₁, hf₁⟩, g₁⟩ ⟨⟨f₂, hf₂⟩, g₂⟩ h
    have hval := congrArg (fun x ↦ x.1) h
    have hf : f₁ = f₂ := AddMonoidHom.ext fun q ↦ funext fun j ↦ by
      have hj := congr_fun (congrArg (fun φ ↦ φ q) hval) j.castSucc
      simpa only [extMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Fin.snoc_castSucc] using hj
    have hg : g₁ = g₂ := AddMonoidHom.ext fun q ↦ by
      have hl := congr_fun (congrArg (fun φ ↦ φ q) hval) (Fin.last k)
      simpa only [extMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Fin.snoc_last] using hl
    exact Prod.ext (Subtype.ext hf) hg
  have hle_nat :
      Nat.card {f : Q →+ (Fin k → QpModZp p) // Injective f} * Nat.card Q ≤
        Nat.card {f : Q →+ (Fin (k + 1) → QpModZp p) // Injective f} := by
    rw [← hcard1, ← Nat.card_prod]
    exact Nat.card_le_card_of_injective extMap hext_inj
  have hle_real :
      (Nat.card {f : Q →+ (Fin k → QpModZp p) // Injective f} : ℝ) * (Nat.card Q : ℝ) ≤
        (Nat.card {f : Q →+ (Fin (k + 1) → QpModZp p) // Injective f} : ℝ) := by
    exact_mod_cast hle_nat
  rw [pow_succ', ← div_div, div_le_div_iff_of_pos_right (pow_pos hposQ k)]
  exact (le_div_iff₀ hposQ).mpr hle_real

private lemma ck_mul_probDk_le_momentMeasure {p : ℕ} [Fact p.Prime] (k : ℕ) (B G : X0 p) :
    ck p k * probDk p k ⟨B⟩ G ≤ momentMeasure p B G := by
  classical
  have hp : p.Prime := Fact.out
  have hfin_hom : Finite (Group0 B →+ Group0 G) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let _ : Fintype {α : Group0 B →+ Group0 G // Injective α} := Fintype.ofFinite _
  rw [probDk_trivial_eq_sum_injCard B G, tsum_fintype, ← mul_assoc,
    mul_div_cancel₀ _ (ck_pos hp k).ne', momentMeasure_apply, surjCard_eq_injCard, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (mu0_pos G).le
  have hle : ∑ α : {α : Group0 B →+ Group0 G // Injective α},
      (Nat.card {f : (Group0 G ⧸ α.1.range) →+ (Fin k → QpModZp p) // Injective f} : ℝ) /
        (Nat.card (Group0 G ⧸ α.1.range) : ℝ) ^ k ≤
      ∑ _α : {α : Group0 B →+ Group0 G // Injective α}, (1 : ℝ) := by
    refine Finset.sum_le_sum fun α _ ↦ ?_
    have : Finite (Group0 G ⧸ α.1.range) :=
      Finite.of_surjective _ QuotientAddGroup.mk_surjective
    exact injCard_div_pow_le_one (fun q ↦ by
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
      obtain ⟨m, hm⟩ := isAddPGroup_group0 G x
      exact ⟨m, by rw [← QuotientAddGroup.mk_nsmul, hm, QuotientAddGroup.mk_zero]⟩) k
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    ← Nat.card_eq_fintype_card] using hle

/-- **Theorem (`\label{limitlemma}`, pointwise, L3836–3995)**:
$\lim_{k \to \infty} d^k(\mathbb{Z}_p^k \times B, G) = \mathbf{Moment}(B)(G)$ pointwise in $G$. -/
theorem tendsto_probDk_trivial_pointwise {p : ℕ} [Fact p.Prime] (B G : X0 p) :
    Tendsto (fun k : ℕ ↦ probDk p k ⟨B⟩ G) atTop (𝓝 (momentMeasure p B G)) := by
  classical
  have hp : p.Prime := Fact.out
  have hfin_hom : Finite (Group0 B →+ Group0 G) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let _ : Fintype {α : Group0 B →+ Group0 G // Injective α} := Fintype.ofFinite _
  have hdiv : Tendsto (fun k : ℕ ↦ mu0 p G / ck p k) atTop (𝓝 (mu0 p G)) := by
    convert (tendsto_const_nhds (x := mu0 p G)).div (tendsto_ck_one hp) one_ne_zero
    rw [div_one]
  have hsum : Tendsto (fun k : ℕ ↦
      ∑ α : {α : Group0 B →+ Group0 G // Injective α},
        (Nat.card {f : (Group0 G ⧸ α.1.range) →+ (Fin k → QpModZp p) // Injective f} : ℝ) /
          (Nat.card (Group0 G ⧸ α.1.range) : ℝ) ^ k)
      atTop (𝓝 (Nat.card {α : Group0 B →+ Group0 G // Injective α} : ℝ)) := by
    have h : Tendsto (fun k ↦
        ∑ α ∈ (Finset.univ : Finset {α : Group0 B →+ Group0 G // Injective α}),
          (Nat.card {f : (Group0 G ⧸ α.1.range) →+ (Fin k → QpModZp p) // Injective f} : ℝ) /
            (Nat.card (Group0 G ⧸ α.1.range) : ℝ) ^ k)
        atTop (𝓝 (∑ _α ∈ (Finset.univ : Finset {α : Group0 B →+ Group0 G // Injective α}),
          (1 : ℝ))) := by
      induction (Finset.univ : Finset {α : Group0 B →+ Group0 G // Injective α})
          using Finset.induction_on with
      | empty => simp
      | insert α s hα ih =>
        simpa only [Finset.sum_insert hα] using (tendsto_injCard_quot_div_pow B G α).add ih
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      ← Nat.card_eq_fintype_card] using h
  have hprod := hdiv.mul hsum
  rw [mul_comm, ← surjCard_eq_injCard G B, ← momentMeasure_apply] at hprod
  exact hprod.congr fun k ↦ by rw [probDk_trivial_eq_sum_injCard B G, tsum_fintype]

/-- **Corollary (`\label{eqn:momentone}`, L4000–4023)**: Every moment measure $\mathbf{Moment}(B)$
is a probability measure on `X0 p`, i.e., $\sum_{G \in X_0} \mu_0(G)\,|\mathrm{Sur}(G, B)| = 1$. -/
theorem hasSum_momentMeasure_one {p : ℕ} [Fact p.Prime] (B : X0 p) :
    HasSum (momentMeasure p B) 1 := by
  classical
  have hp : p.Prime := Fact.out
  let a : ℕ → X0 p → ℝ := fun k G ↦ ck p k * probDk p k ⟨B⟩ G
  have ha_nonneg : ∀ k G, 0 ≤ a k G := fun k G ↦ mul_nonneg (ck_pos hp k).le (probDk_nonneg ⟨B⟩ G)
  have ha_hasSum : ∀ k, HasSum (a k) (ck p k) := fun k ↦ by
    simpa only [a, mul_one] using (hasSum_probDk_one (p := p) (k := k) ⟨B⟩).mul_left (ck p k)
  have ha_mono : ∀ G, Monotone fun k ↦ a k G := fun G k₁ k₂ hle ↦ by
    have hfin_hom : Finite (Group0 B →+ Group0 G) :=
      Finite.of_injective DFunLike.coe DFunLike.coe_injective
    let _ : Fintype {α : Group0 B →+ Group0 G // Injective α} := Fintype.ofFinite _
    simp only [a, probDk_trivial_eq_sum_injCard B G, tsum_fintype, ← mul_assoc,
      mul_div_cancel₀ _ (ck_pos hp _).ne']
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ ↦ ?_) (mu0_pos G).le
    have : Finite (Group0 G ⧸ α.1.range) := Finite.of_surjective _ QuotientAddGroup.mk_surjective
    exact injCard_div_pow_mono (fun q ↦ by
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
      obtain ⟨m, hm⟩ := isAddPGroup_group0 G x
      exact ⟨m, by rw [← QuotientAddGroup.mk_nsmul, hm, QuotientAddGroup.mk_zero]⟩) hle
  have ha_tendsto : ∀ G, Tendsto (fun k ↦ a k G) atTop (𝓝 (momentMeasure p B G)) := fun G ↦ by
    simpa only [a, one_mul] using (tendsto_ck_one hp).mul (tendsto_probDk_trivial_pointwise B G)
  have hfin_le : ∀ s : Finset (X0 p), ∑ G ∈ s, momentMeasure p B G ≤ 1 := fun s ↦ by
    have hlim_s : Tendsto (fun k ↦ ∑ G ∈ s, a k G) atTop (𝓝 (∑ G ∈ s, momentMeasure p B G)) := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert G s hG ih =>
        simpa only [Finset.sum_insert hG] using (ha_tendsto G).add ih
    have hle_ck : ∀ k, ∑ G ∈ s, a k G ≤ ck p k := fun k ↦ by
      rw [← (ha_hasSum k).tsum_eq]
      exact (ha_hasSum k).summable.sum_le_tsum s fun G _ ↦ ha_nonneg k G
    exact le_of_tendsto_of_tendsto hlim_s (tendsto_ck_one hp) (Eventually.of_forall hle_ck)
  have hsumm : Summable (momentMeasure p B) :=
    summable_of_sum_le (fun G ↦ momentMeasure_nonneg B G) hfin_le
  have htsum_le : (∑' G : X0 p, momentMeasure p B G) ≤ 1 :=
    Real.tsum_le_of_sum_le (fun G ↦ momentMeasure_nonneg B G) hfin_le
  have htsum_ge : 1 ≤ ∑' G : X0 p, momentMeasure p B G := by
    have hle_k : ∀ k, ck p k ≤ ∑' G : X0 p, momentMeasure p B G := fun k ↦ by
      rw [← (ha_hasSum k).tsum_eq]
      exact (ha_hasSum k).summable.tsum_le_tsum (fun G ↦ ck_mul_probDk_le_momentMeasure k B G) hsumm
    exact le_of_tendsto' (tendsto_ck_one hp) hle_k
  exact (le_antisymm htsum_le htsum_ge) ▸ hsumm.hasSum

/-- Total mass equality $\sum_{G \in X_0} \mathbf{Moment}(B)(G) = 1$. -/
theorem tsum_momentMeasure_eq_one {p : ℕ} [Fact p.Prime] (B : X0 p) :
    (∑' G : X0 p, momentMeasure p B G) = 1 :=
  (hasSum_momentMeasure_one B).tsum_eq

/-- Equivalent injection-count form $\sum_{G \in X_0} \mu_0(G)\,|\mathrm{Inj}(B, G)| = 1$. -/
theorem hasSum_mu0_mul_injCard {p : ℕ} [Fact p.Prime] (B : X0 p) :
    HasSum (fun G : X0 p ↦ mu0 p G * (Nat.card {α : Group0 B →+ Group0 G // Injective α} : ℝ)) 1 :=
  (hasSum_momentMeasure_one B).congr_fun fun G ↦ by
    rw [momentMeasure_apply, surjCard_eq_injCard, mul_comm]

/-- **Theorem (`\label{thm:matricesandcl}`, Friedman–Washington 1989, L744–755)**:
For Haar-random $n \times n$ matrices $M$ over $\mathbb{Z}_p$, the probability that
$\mathrm{coker}(M) \cong \mathrm{Group0}\,G$ converges to $\mu_0(G)$ as $n \to \infty$. -/
theorem friedman_washington (p : ℕ) [Fact p.Prime] (G : X0 p) :
    Tendsto
      (fun n : ℕ ↦
        (haarProb (Matrix (Fin n) (Fin n) ℤ_[p])).real
          {M | Nonempty (matrixCoker M ≃+ Group0 G)})
      atTop (𝓝 (mu0 p G)) := by
  have hlim : Tendsto (fun n : ℕ ↦ probDk p n ⟨trivialX0 p⟩ G) atTop (𝓝 (mu0 p G)) := by
    simpa only [momentMeasure_trivialX0] using tendsto_probDk_trivial_pointwise (trivialX0 p) G
  refine hlim.congr fun n ↦ ?_
  let M0 : Matrix (Fin 0) (Fin 0) ℤ_[p] := Matrix.of fun i ↦ Fin.elim0 i
  have hM0_det : M0.det ≠ 0 := by simp [M0]
  have hsub0 : Subsingleton (matrixCoker M0) := by
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    congr 1; ext i; exact Fin.elim0 i
  have hsubT : Subsingleton (Group0 (trivialX0 p)) := by
    have hp : p.Prime := Fact.out
    have hcard : Nat.card (Group0 (trivialX0 p)) = 1 := by
      have hpart : (trivialX0 p).part.1 = 0 := by rw [trivialX0_def]; rfl
      rw [natCard_group0 hp, hpart, pow_zero]
    rcases Nat.card_eq_one_iff_unique.mp hcard with ⟨u⟩
    exact inferInstance
  let e0 : matrixCoker M0 ≃+ Group0 (trivialX0 p) :=
    { toFun := fun _ ↦ 0, invFun := fun _ ↦ 0
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ Subsingleton.elim _ _
      map_add' := fun _ _ ↦ (add_zero 0).symm }
  have hblock := haarProb_coker_matrixLemmaBlock_eq_probDk (p := p) (n := 0) (k := n) hM0_det e0 G
  rw [← hblock]
  let eMat : (Matrix (Fin n) (Fin 0) ℤ_[p] × Matrix (Fin n) (Fin n) ℤ_[p]) ≃+
      Matrix (Fin n) (Fin n) ℤ_[p] :=
    { toFun := fun x ↦ x.2
      invFun := fun C ↦ (Matrix.of fun _ j ↦ Fin.elim0 j, C)
      left_inv := fun ⟨V, C⟩ ↦ Prod.ext (Matrix.ext fun _ j ↦ Fin.elim0 j) rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  have heMat_cont : Continuous eMat := continuous_snd
  have hmap : Measure.map eMat
      (haarProb (Matrix (Fin n) (Fin 0) ℤ_[p] × Matrix (Fin n) (Fin n) ℤ_[p])) =
      haarProb (Matrix (Fin n) (Fin n) ℤ_[p]) :=
    haarProb_map_addEquiv eMat heMat_cont
  have hset : eMat ⁻¹' {M | Nonempty (matrixCoker M ≃+ Group0 G)} =
      {x | Nonempty (matrixCoker (matrixLemmaBlock M0 x.1 x.2) ≃+ Group0 G)} := by
    ext ⟨V, C⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, eMat, AddEquiv.coe_mk, Equiv.coe_fn_mk]
    have hM_eq : ∀ (M₁ : Matrix (Fin n) (Fin n) ℤ_[p])
        (M₂ : Matrix (Fin (0 + n)) (Fin (0 + n)) ℤ_[p]),
        (∀ i j, M₂ (finCongr (zero_add n).symm i) (finCongr (zero_add n).symm j) = M₁ i j) →
        Nonempty (matrixCoker M₁ ≃+ matrixCoker M₂) := fun M₁ M₂ h ↦ by
      let eIdx : Fin (0 + n) ≃ Fin n := finCongr (zero_add n)
      let eVec : (Fin n → ℤ_[p]) ≃ₗ[ℤ_[p]] (Fin (0 + n) → ℤ_[p]) :=
        LinearEquiv.funCongrLeft ℤ_[p] ℤ_[p] eIdx
      have hsub : (LinearMap.range M₁.mulVecLin).map (eVec : _ →ₗ[ℤ_[p]] _) =
          LinearMap.range M₂.mulVecLin := by
        ext y
        simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_coe]
        constructor
        · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
          refine ⟨eVec v, funext fun i ↦ ?_⟩
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, eVec,
            LinearEquiv.funCongrLeft_apply]
          rw [← eIdx.symm.sum_comp]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hij := h (eIdx i) j
          have hi : finCongr (zero_add n).symm (eIdx i) = i := eIdx.symm_apply_apply i
          have hj : finCongr (zero_add n).symm j = eIdx.symm j := rfl
          rw [hi, hj] at hij
          change M₂ i (eIdx.symm j) * v (eIdx (eIdx.symm j)) = M₁ (eIdx i) j * v j
          rw [hij, eIdx.apply_symm_apply]
        · rintro ⟨w, rfl⟩
          refine ⟨M₁.mulVecLin (eVec.symm w), ⟨eVec.symm w, rfl⟩, funext fun i ↦ ?_⟩
          change ∑ j : Fin n, M₁ (eIdx i) j * w (eIdx.symm j) =
            ∑ j : Fin (0 + n), M₂ i j * w j
          rw [← eIdx.symm.sum_comp]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hij := h (eIdx i) j
          have hi : finCongr (zero_add n).symm (eIdx i) = i := eIdx.symm_apply_apply i
          have hj : finCongr (zero_add n).symm j = eIdx.symm j := rfl
          rw [hi, hj] at hij
          rw [hij]
      exact ⟨(Submodule.Quotient.equiv _ _ eVec hsub).toAddEquiv⟩
    obtain ⟨ec⟩ := hM_eq C (matrixLemmaBlock M0 V C) fun i j ↦ by
      have hi : finCongr (zero_add n).symm i = Fin.natAdd 0 i := Fin.ext (zero_add i.1).symm
      have hj : finCongr (zero_add n).symm j = Fin.natAdd 0 j := Fin.ext (zero_add j.1).symm
      rw [hi, hj, matrixLemmaBlock_def, augmentBorder_natAdd_natAdd]
    exact ⟨fun ⟨e⟩ ↦ ⟨ec.symm.trans e⟩, fun ⟨e⟩ ↦ ⟨ec.trans e⟩⟩
  have hmeas_set : MeasurableSet {M : Matrix (Fin n) (Fin n) ℤ_[p] |
      Nonempty (matrixCoker M ≃+ Group0 G)} :=
    (isOpen_matrixCoker_addEquiv G).measurableSet
  rw [Measure.real_def, Measure.real_def, ← hmap, Measure.map_apply heMat_cont.measurable hmeas_set,
    hset]

end PointwiseLimitAndNormalization

/-! ### 3. The Curious Formula on `X0 p` -/

section CuriousFormulaX0

/-- **Theorem (`\label{thm:curioussum:mainbody}`, `HasSum` form, L4947–4954)**:
$c_0 \sum_{G \in X_0} \frac{|\mathrm{Sur}(G, F_1)|\,|\mathrm{Sur}(G, F_2)|}{|\mathrm{Aut}(G)|}
= \sum_{G' \in X_0} \frac{|\mathrm{Sur}(F_1, G')|\,|\mathrm{Sur}(F_2, G')|}{|\mathrm{Aut}(G')|}$. -/
theorem hasSum_curiousFormula_X0 (p : ℕ) [Fact p.Prime] (F₁ F₂ : X0 p) :
    HasSum
      (fun G : X0 p ↦
        mu0 p G * (surjCard p G F₁ : ℝ) * (surjCard p G F₂ : ℝ))
      (∑' G' : X0 p,
        (surjCard p F₁ G' * surjCard p F₂ G' : ℝ) / (Nat.card (Group0 G' ≃+ Group0 G') : ℝ)) := by
  have hp : p.Prime := Fact.out
  have h := hasSum_curiousFormula (isFiniteAbelianPGroupReps_group0 hp)
    (isAddPGroup_group0 F₁) (isAddPGroup_group0 F₂) (mu := mu0 p) fun B ↦
      (hasSum_momentMeasure_one B).congr_fun fun G ↦ by
        rw [momentMeasure_apply, surjCard_def, mul_comm]
  simpa only [surjCard_def] using h

/-- **Theorem (`\label{thm:curioussum:mainbody}`, `tsum` equality, L4947–4954)**:
$c_0 \sum_{G \in X_0} \frac{|\mathrm{Sur}(G, F_1)|\,|\mathrm{Sur}(G, F_2)|}{|\mathrm{Aut}(G)|}
= \sum_{G' \in X_0} \frac{|\mathrm{Sur}(F_1, G')|\,|\mathrm{Sur}(F_2, G')|}{|\mathrm{Aut}(G')|}$. -/
theorem curiousFormula_X0_tsum_eq (p : ℕ) [Fact p.Prime] (F₁ F₂ : X0 p) :
    c0 p * (∑' G : X0 p,
        (surjCard p G F₁ * surjCard p G F₂ : ℝ) / (Nat.card (Group0 G ≃+ Group0 G) : ℝ)) =
      ∑' G' : X0 p,
        (surjCard p F₁ G' * surjCard p F₂ G' : ℝ) / (Nat.card (Group0 G' ≃+ Group0 G') : ℝ) := by
  have h := (hasSum_curiousFormula_X0 p F₁ F₂).tsum_eq
  rw [← h, ← tsum_mul_left]
  refine tsum_congr fun G ↦ ?_
  rw [mu0_apply]
  ring

end CuriousFormulaX0

/-! ### 4. $L^1(X_0)$ and $L^2(X_0, \mu_0)^*$ Limits of $d^k(\mathbb{Z}_p^k \times B)$ -/

section L1AndL2Limits

/-- The distribution $d^k(\mathbb{Z}_p^k \times B, \cdot)$ as an element of `MeasureL1 (X0 p)`. -/
noncomputable def probDkTrivialL1 (p k : ℕ) [Fact p.Prime] (B : X0 p) : MeasureL1 (X0 p) :=
  measureL1OfFun (fun G ↦ probDk p k ⟨B⟩ G) <|
    (hasSum_probDk_one (p := p) (k := k) ⟨B⟩).summable.congr fun G ↦
      (abs_of_nonneg (probDk_nonneg ⟨B⟩ G)).symm

@[simp, grind =]
lemma probDkTrivialL1_apply (p k : ℕ) [Fact p.Prime] (B G : X0 p) :
    probDkTrivialL1 p k B G = probDk p k ⟨B⟩ G :=
  measureL1OfFun_apply _ _ G

lemma probDkTrivialL1_def (p k : ℕ) [Fact p.Prime] (B : X0 p) :
    (probDkTrivialL1 p k B : X0 p → ℝ) = fun G ↦ probDk p k ⟨B⟩ G :=
  funext fun G ↦ probDkTrivialL1_apply p k B G

/-- The moment measure $\mathbf{Moment}(B)$ as an element of `MeasureL1 (X0 p)`. -/
noncomputable def momentMeasureL1 (p : ℕ) [Fact p.Prime] (B : X0 p) : MeasureL1 (X0 p) :=
  measureL1OfFun (momentMeasure p B) <|
    (hasSum_momentMeasure_one B).summable.congr fun G ↦
      (abs_of_nonneg (momentMeasure_nonneg B G)).symm

@[simp, grind =]
lemma momentMeasureL1_apply (p : ℕ) [Fact p.Prime] (B G : X0 p) :
    momentMeasureL1 p B G = momentMeasure p B G :=
  measureL1OfFun_apply _ _ G

lemma momentMeasureL1_def (p : ℕ) [Fact p.Prime] (B : X0 p) :
    (momentMeasureL1 p B : X0 p → ℝ) = momentMeasure p B :=
  funext fun G ↦ momentMeasureL1_apply p B G

/-- **Theorem (`\label{limitlemma}`, $L^1$ norm convergence, L4029–4051)**:
$\lim_{k \to \infty} \sum_{G \in X_0} |d^k(\mathbb{Z}_p^k \times B, G) - \mathbf{Moment}(B)(G)|
= 0$. -/
theorem tendsto_probDk_trivial_L1_tsum {p : ℕ} [Fact p.Prime] (B : X0 p) :
    Tendsto (fun k : ℕ ↦ ∑' G : X0 p, |probDk p k ⟨B⟩ G - momentMeasure p B G|) atTop (𝓝 0) := by
  have hp : p.Prime := Fact.out
  have hck_diff : Tendsto (fun k : ℕ ↦
      ∑' G : X0 p, |ck p k * probDk p k ⟨B⟩ G - momentMeasure p B G|) atTop (𝓝 0) := by
    have hdom := tendsto_tsum_of_dominated_convergence
      (f := fun k G ↦ |ck p k * probDk p k ⟨B⟩ G - momentMeasure p B G|)
      (g := fun _ ↦ (0 : ℝ))
      (bound := momentMeasure p B)
      (hasSum_momentMeasure_one B).summable
      (fun G ↦ by
        have h := ((tendsto_ck_one hp).mul (tendsto_probDk_trivial_pointwise B G)).sub
          (tendsto_const_nhds (x := momentMeasure p B G))
        simpa only [one_mul, sub_self, abs_zero] using h.abs)
      (Eventually.of_forall fun k G ↦ by
        have h0 : 0 ≤ ck p k * probDk p k ⟨B⟩ G :=
          mul_nonneg (ck_pos hp k).le (probDk_nonneg ⟨B⟩ G)
        rw [Real.norm_eq_abs, abs_abs, abs_of_nonpos (sub_nonpos.mpr
          (ck_mul_probDk_le_momentMeasure k B G))]
        linarith)
    simpa only [tsum_zero] using hdom
  have hbound : ∀ k : ℕ,
      ∑' G : X0 p, |probDk p k ⟨B⟩ G - momentMeasure p B G| ≤
        |1 - ck p k| + ∑' G : X0 p, |ck p k * probDk p k ⟨B⟩ G - momentMeasure p B G| := fun k ↦ by
    have hs1 : Summable fun G : X0 p ↦ |probDk p k ⟨B⟩ G - momentMeasure p B G| :=
      ((hasSum_probDk_one (p := p) (k := k) ⟨B⟩).summable.add
        (hasSum_momentMeasure_one B).summable).of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun G ↦ by
        have h1 := probDk_nonneg (p := p) (k := k) ⟨B⟩ G
        have h2 := momentMeasure_nonneg B G
        exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg h1, abs_of_nonneg h2])
    have hs2 : Summable fun G : X0 p ↦ |ck p k * probDk p k ⟨B⟩ G - momentMeasure p B G| :=
      (hasSum_momentMeasure_one B).summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun G ↦ by
        have h0 : 0 ≤ ck p k * probDk p k ⟨B⟩ G :=
          mul_nonneg (ck_pos hp k).le (probDk_nonneg ⟨B⟩ G)
        rw [abs_of_nonpos (sub_nonpos.mpr (ck_mul_probDk_le_momentMeasure k B G))]
        linarith
    have hs3 : Summable fun G : X0 p ↦ |1 - ck p k| * probDk p k ⟨B⟩ G :=
      (hasSum_probDk_one (p := p) (k := k) ⟨B⟩).summable.mul_left _
    have htsum3 : ∑' G : X0 p, |1 - ck p k| * probDk p k ⟨B⟩ G = |1 - ck p k| := by
      rw [tsum_mul_left, (hasSum_probDk_one (p := p) (k := k) ⟨B⟩).tsum_eq, mul_one]
    rw [← htsum3, ← hs3.tsum_add hs2]
    refine hs1.tsum_le_tsum (fun G ↦ ?_) (hs3.add hs2)
    have hsplit : probDk p k ⟨B⟩ G - momentMeasure p B G =
        (1 - ck p k) * probDk p k ⟨B⟩ G + (ck p k * probDk p k ⟨B⟩ G - momentMeasure p B G) := by
      ring
    rw [hsplit]
    exact (abs_add_le _ _).trans_eq (by
      rw [abs_mul, abs_of_nonneg (probDk_nonneg ⟨B⟩ G)])
  have hupper : Tendsto (fun k : ℕ ↦
      |1 - ck p k| + ∑' G : X0 p, |ck p k * probDk p k ⟨B⟩ G - momentMeasure p B G|)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ |1 - ck p k|) atTop (𝓝 0) := by
      simpa only [sub_self, abs_zero] using
        ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_ck_one hp)).abs
    simpa only [add_zero] using h1.add hck_diff
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun k ↦ tsum_nonneg fun _ ↦ abs_nonneg _) hbound

/-- **Theorem (`\label{limitlemma}`, in `MeasureL1 (X0 p)`, L4029–4051)**:
$d^k(\mathbb{Z}_p^k \times B) \to \mathbf{Moment}(B)$ in $L^1(X_0)$ as $k \to \infty$. -/
theorem tendsto_probDkTrivialL1 {p : ℕ} [Fact p.Prime] (B : X0 p) :
    Tendsto (fun k : ℕ ↦ probDkTrivialL1 p k B) atTop (𝓝 (momentMeasureL1 p B)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine (tendsto_probDk_trivial_L1_tsum B).congr fun k ↦ ?_
  rw [measureL1_norm_eq_tsum]
  exact tsum_congr fun G ↦ by simp

/-- **$L^2^*$ bound (`\label{l2bound}`, L4076–4089)**:
$\sum_{G \in X_0} \mathbf{Moment}(B)(G)^2 / \mu_0(G) < \infty$. -/
theorem summable_momentMeasure_sq_div {p : ℕ} [Fact p.Prime] (B : X0 p) :
    Summable (fun G : X0 p ↦ (momentMeasure p B G) ^ 2 / mu0 p G) :=
  (hasSum_curiousFormula_X0 p B B).summable.congr fun G ↦ by
    rw [momentMeasure_apply]
    have hne : mu0 p G ≠ 0 := (mu0_pos G).ne'
    field_simp [hne]

/-- The moment measure $\mathbf{Moment}(B)$ as an element of $L^2(X_0, \mu_0)^*$. -/
noncomputable def momentMeasureL2 (p : ℕ) [Fact p.Prime] (B : X0 p) :
    DualMeasureL2 (mu0 p) (fun _ ↦ mu0_pos _) :=
  dualMeasureL2OfFun (mu0 p) (fun _ ↦ mu0_pos _) (momentMeasure p B)
    (summable_momentMeasure_sq_div B)

@[simp, grind =]
lemma momentMeasureL2_apply (p : ℕ) [Fact p.Prime] (B G : X0 p) :
    momentMeasureL2 p B G = momentMeasure p B G := by
  exact dualMeasureL2OfFun_apply _ _ _ _ G

lemma momentMeasureL2_def (p : ℕ) [Fact p.Prime] (B : X0 p) :
    momentMeasureL2 p B = dualMeasureL2OfFun (mu0 p) (fun _ ↦ mu0_pos _) (momentMeasure p B)
      (summable_momentMeasure_sq_div B) := by rfl

/-- The distribution $d^k(\mathbb{Z}_p^k \times B, \cdot)$ as an element of $L^2(X_0, \mu_0)^*$. -/
noncomputable def probDkTrivialL2 (p k : ℕ) [Fact p.Prime] (B : X0 p) :
    DualMeasureL2 (mu0 p) (fun _ ↦ mu0_pos _) :=
  dualMeasureL2OfFun (mu0 p) (fun _ ↦ mu0_pos _) (fun G ↦ probDk p k ⟨B⟩ G) <| by
    have hp : p.Prime := Fact.out
    have hck : 0 < ck p k := ck_pos hp k
    refine ((summable_momentMeasure_sq_div B).mul_left ((ck p k)⁻¹ ^ 2)).of_nonneg_of_le
      (fun G ↦ div_nonneg (sq_nonneg _) (mu0_pos G).le) fun G ↦ ?_
    have hle : probDk p k ⟨B⟩ G ≤ (ck p k)⁻¹ * momentMeasure p B G := by
      rw [inv_mul_eq_div, le_div_iff₀' hck]
      exact ck_mul_probDk_le_momentMeasure k B G
    have hsq : (probDk p k ⟨B⟩ G) ^ 2 ≤ ((ck p k)⁻¹ * momentMeasure p B G) ^ 2 :=
      pow_le_pow_left₀ (probDk_nonneg ⟨B⟩ G) hle 2
    rw [mul_pow] at hsq
    calc (probDk p k ⟨B⟩ G) ^ 2 / mu0 p G
        ≤ ((ck p k)⁻¹ ^ 2 * (momentMeasure p B G) ^ 2) / mu0 p G :=
          div_le_div_of_nonneg_right hsq (mu0_pos G).le
      _ = (ck p k)⁻¹ ^ 2 * ((momentMeasure p B G) ^ 2 / mu0 p G) := by ring

@[simp, grind =]
lemma probDkTrivialL2_apply (p k : ℕ) [Fact p.Prime] (B G : X0 p) :
    probDkTrivialL2 p k B G = probDk p k ⟨B⟩ G := by
  exact dualMeasureL2OfFun_apply _ _ _ _ G

lemma probDkTrivialL2_def (p k : ℕ) [Fact p.Prime] (B : X0 p) :
    (probDkTrivialL2 p k B : X0 p → ℝ) = fun G ↦ probDk p k ⟨B⟩ G :=
  funext fun G ↦ probDkTrivialL2_apply p k B G

/-- **Lemma (`\label{limitlemma}`, in $L^2(X_0, \mu_0)^*$, L4057–4089)**:
$d^k(\mathbb{Z}_p^k \times B) \to \mathbf{Moment}(B)$ in $L^2(X_0, \mu_0)^*$ as $k \to \infty$. -/
theorem tendsto_probDkTrivialL2 {p : ℕ} [Fact p.Prime] (B : X0 p) :
    Tendsto (fun k : ℕ ↦ probDkTrivialL2 p k B) atTop (𝓝 (momentMeasureL2 p B)) := by
  have hp : p.Prime := Fact.out
  have hck_norm : Tendsto (fun k : ℕ ↦ ‖ck p k • probDkTrivialL2 p k B - momentMeasureL2 p B‖ ^ 2)
      atTop (𝓝 0) := by
    have hdom := tendsto_tsum_of_dominated_convergence
      (f := fun k G ↦ (ck p k * probDk p k ⟨B⟩ G - momentMeasure p B G) ^ 2 / mu0 p G)
      (g := fun _ ↦ (0 : ℝ))
      (bound := fun G ↦ (momentMeasure p B G) ^ 2 / mu0 p G)
      (summable_momentMeasure_sq_div B)
      (fun G ↦ by
        have h := (((tendsto_ck_one hp).mul (tendsto_probDk_trivial_pointwise B G)).sub
          (tendsto_const_nhds (x := momentMeasure p B G))).pow 2
        simpa only [one_mul, sub_self, sq, mul_zero, zero_div] using h.div_const (mu0 p G))
      (Eventually.of_forall fun k G ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (mu0_pos G).le)]
        refine div_le_div_of_nonneg_right ?_ (mu0_pos G).le
        have h1 : 0 ≤ ck p k * probDk p k ⟨B⟩ G :=
          mul_nonneg (ck_pos hp k).le (probDk_nonneg ⟨B⟩ G)
        have h2 : ck p k * probDk p k ⟨B⟩ G ≤ momentMeasure p B G :=
          ck_mul_probDk_le_momentMeasure k B G
        nlinarith)
    have hdom0 : Tendsto
        (fun k : ℕ ↦ ∑' G : X0 p, (ck p k * probDk p k ⟨B⟩ G - momentMeasure p B G) ^ 2 / mu0 p G)
        atTop (𝓝 0) := by
      simpa only [tsum_zero] using hdom
    refine hdom0.congr fun k ↦ ?_
    rw [dualMeasureL2_norm_sq_eq_tsum]
    exact tsum_congr fun G ↦ by
      simp [SimpleGraph.weightedL2_apply_sub, SimpleGraph.weightedL2_apply_smul]
  have hck_tendsto : Tendsto (fun k : ℕ ↦ ck p k • probDkTrivialL2 p k B)
      atTop (𝓝 (momentMeasureL2 p B)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsqrt := hck_norm.sqrt
    simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsqrt
  have hinv : Tendsto (fun k : ℕ ↦ (ck p k)⁻¹) atTop (𝓝 1) := by
    simpa only [inv_one] using (tendsto_ck_one hp).inv₀ one_ne_zero
  have hfinal := hinv.smul hck_tendsto
  rw [one_smul] at hfinal
  refine hfinal.congr fun k ↦ ?_
  rw [smul_smul, inv_mul_cancel₀ (ck_pos hp k).ne', one_smul]

/-- Embedding `momentMeasureL2 p B` into `MeasureL1 (X0 p)` yields `momentMeasureL1 p B`. -/
@[simp, grind =]
theorem dualMeasureL2ToL1CLM_momentMeasureL2 (p : ℕ) [Fact p.Prime] (B : X0 p) :
    dualMeasureL2ToL1CLM (mu0 p) (fun _ ↦ mu0_pos _) (hasSum_mu0_one p) (momentMeasureL2 p B) =
      momentMeasureL1 p B := by
  ext G; simp

end L1AndL2Limits

/-! ### 5. Linear Moment Operators and $\delta_0$ on Finitely Supported Measures -/

section LinearMomentAndSmallDelta

/-- Linear moment operator $\mathbf{Moment} : (X_0 \to_0 \mathbb{R}) \to L^1(X_0)$
(Definition L4257). -/
noncomputable def momentOpL1 (p : ℕ) [Fact p.Prime] : (X0 p →₀ ℝ) →ₗ[ℝ] MeasureL1 (X0 p) :=
  Finsupp.linearCombination ℝ (momentMeasureL1 p)

lemma momentOpL1_def (p : ℕ) [Fact p.Prime] :
    momentOpL1 p = Finsupp.linearCombination ℝ (momentMeasureL1 p) := by rfl

@[simp, grind =]
lemma momentOpL1_single (p : ℕ) [Fact p.Prime] (F : X0 p) (c : ℝ) :
    momentOpL1 p (Finsupp.single F c) = c • momentMeasureL1 p F := by
  rw [momentOpL1_def, Finsupp.linearCombination_single]

/-- Linear moment operator $\mathbf{Moment} : (X_0 \to_0 \mathbb{R}) \to L^2(X_0, \mu_0)^*$. -/
noncomputable def momentOpL2 (p : ℕ) [Fact p.Prime] :
    (X0 p →₀ ℝ) →ₗ[ℝ] DualMeasureL2 (mu0 p) (fun _ ↦ mu0_pos _) :=
  Finsupp.linearCombination ℝ (momentMeasureL2 p)

lemma momentOpL2_def (p : ℕ) [Fact p.Prime] :
    momentOpL2 p = Finsupp.linearCombination ℝ (momentMeasureL2 p) := by rfl

@[simp, grind =]
lemma momentOpL2_single (p : ℕ) [Fact p.Prime] (F : X0 p) (c : ℝ) :
    momentOpL2 p (Finsupp.single F c) = c • momentMeasureL2 p F := by
  rw [momentOpL2_def, Finsupp.linearCombination_single]

/-- Compatibility of `momentOpL1` and `momentOpL2` under `dualMeasureL2ToL1CLM`. -/
theorem dualMeasureL2ToL1CLM_momentOpL2 (p : ℕ) [Fact p.Prime] (ν : X0 p →₀ ℝ) :
    dualMeasureL2ToL1CLM (mu0 p) (fun _ ↦ mu0_pos _) (hasSum_mu0_one p) (momentOpL2 p ν) =
      momentOpL1 p ν := by
  induction ν using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single F c => simp

private lemma linearCombination_momentMeasure_eq (p : ℕ) [Fact p.Prime]
    (l : X0 p →₀ ℝ) (G : X0 p) :
    (Finsupp.linearCombination ℝ (momentMeasure p) l) G =
      ((Finsupp.linearCombination ℝ (momentMeasureL2 p)) l) G := by
  induction l using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg, SimpleGraph.weightedL2_apply_add]
  | single F c => simp [SimpleGraph.weightedL2_apply_smul]

/-- Linear independence of the moment vectors `momentMeasureL2 p` in $L^2(X_0, \mu_0)^*$. -/
theorem linearIndependent_momentMeasureL2 (p : ℕ) [Fact p.Prime] :
    LinearIndependent ℝ (momentMeasureL2 p) := by
  rw [linearIndependent_iff]
  intro l hl
  refine linearIndependent_iff.mp (linearIndependent_momentMeasure p) l ?_
  ext G
  have hG : ((Finsupp.linearCombination ℝ (momentMeasureL2 p)) l) G = 0 := by
    simpa using congrArg (fun v : DualMeasureL2 (mu0 p) (fun _ ↦ mu0_pos _) ↦ v G) hl
  change (Finsupp.linearCombination ℝ (momentMeasure p)) l G = 0
  rw [linearCombination_momentMeasure_eq, hG]

/-- The finitely supported measure $\delta_0(G)$ sending $B \mapsto \mathbb{P}(\delta_0 G = B)$. -/
noncomputable def smallDelta0Finsupp (p : ℕ) [Fact p.Prime] (G : X0 p) : X0 p →₀ ℝ :=
  Finsupp.onFinset (icFinsetX0 G) (fun B ↦ probSmallDelta0 p G B) fun B hB ↦ by
    rw [mem_icFinsetX0]
    by_contra hnot
    exact hB (probSmallDelta0_eq_zero_of_not_le hnot)

@[simp, grind =]
lemma smallDelta0Finsupp_apply (p : ℕ) [Fact p.Prime] (G B : X0 p) :
    smallDelta0Finsupp p G B = probSmallDelta0 p G B :=
  Finsupp.onFinset_apply

/-- The linear operator $\delta_0 : (X_0 \to_0 \mathbb{R}) \to (X_0 \to_0 \mathbb{R})$
(Definition L4119) sending $\mathbf{1}_G$ to the kernel distribution of a uniform random character
$G \to \mathbb{Q}_p / \mathbb{Z}_p$. -/
noncomputable def smallDelta0Linear (p : ℕ) [Fact p.Prime] :
    (X0 p →₀ ℝ) →ₗ[ℝ] (X0 p →₀ ℝ) :=
  Finsupp.linearCombination ℝ (smallDelta0Finsupp p)

lemma smallDelta0Linear_def (p : ℕ) [Fact p.Prime] :
    smallDelta0Linear p = Finsupp.linearCombination ℝ (smallDelta0Finsupp p) := by rfl

@[simp, grind =]
lemma smallDelta0Linear_single (p : ℕ) [Fact p.Prime] (G : X0 p) (c : ℝ) :
    smallDelta0Linear p (Finsupp.single G c) = c • smallDelta0Finsupp p G := by
  rw [smallDelta0Linear_def, Finsupp.linearCombination_single]

@[grind =]
lemma smallDelta0Linear_single_apply (p : ℕ) [Fact p.Prime] (G B : X0 p) :
    smallDelta0Linear p (Finsupp.single G 1) B = probSmallDelta0 p G B := by
  simp

end LinearMomentAndSmallDelta

end Papers.arxiv_2408_06492
