module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Bagarello, Sergiusz Kuzel, "On
   Positive Vectors in Indefinite Inner Product Spaces", arXiv:2411.04247,
   https://arxiv.org/abs/2411.04247. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_04247/README.md.
-/

public import Papers.arxiv_2411_04247.Defs
public import Papers.arxiv_2411_04247.Decompositions
public import PaperLib.Analysis.InnerProductSpace.KreinSpace
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

/-!
# One-Parameter Unitary Groups in Krein Spaces

Formalization of Section 3.2 (`\label{aa1}`, `main.tex:800-913`) of Bagarello--Kużel, *"On
Positive Vectors in Indefinite Inner Product Spaces"* (`arXiv:2411.04247v1`), under standard
Lean axioms.

## Main declarations

- **Evolved decompositions & extended group**: `evolvedDecomp`,
  `evolvedSymm_comp`, `evolvedDecomp_decompNorm_apply`,
  `lemma_new1`, `cor_uf64b`, `unitaryGroupExt` ($U_{ext}$),
  and `prop_uf50`.

## Source correspondence

From `main.tex` (`arXiv:2411.04247v1`, L800--913):
- Subsection 3.2 (`\label{aa1}`, L800--913): `\label{uf15}`, `\label{uf50}`.
-/

public section

noncomputable section

open Complex InnerProductSpace

open scoped ComplexConjugate InnerProductSpace Topology

namespace Papers.arxiv_2411_04247

section EvolvedDecompositions

variable {H : Type*} [AddCommGroup H] [Module ℂ H] {B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ}

private theorem clm_inner_eq_of_denseRange {hB : B.IsSymm} {L : FundamentalDecomp B}
    {K₁ K₂ : Type*} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂]
    (A C : DecompExt hB L →L[ℂ] K₁) (D E : DecompExt hB L →L[ℂ] K₂)
    (hfg : ∀ f g : H,
      ⟪A (decompEmbed hB L f), C (decompEmbed hB L g)⟫_ℂ =
        ⟪D (decompEmbed hB L f), E (decompEmbed hB L g)⟫_ℂ)
    (u v : DecompExt hB L) : ⟪A u, C v⟫_ℂ = ⟪D u, E v⟫_ℂ := by
  refine (denseRange_decompEmbed hB L).induction ?_ (isClosed_eq (by fun_prop) (by fun_prop)) u
  rintro _ ⟨f, rfl⟩
  refine (denseRange_decompEmbed hB L).induction ?_ (isClosed_eq (by fun_prop) (by fun_prop)) v
  rintro _ ⟨g, rfl⟩
  exact hfg f g

private theorem group_symm_eq_neg {U : ℝ → H ≃ₗ[ℂ] H} (hU0 : U 0 = 1)
    (hUadd : ∀ s t : ℝ, U (s + t) = U s * U t) (t : ℝ) :
    (U t).symm = U (-t) := by
  ext f
  have h1 : (U t * U (-t)) f = f := by
    rw [← hUadd t (-t), add_neg_cancel, hU0, one_apply_eq_self]
  exact (U t).symm_apply_eq.mpr h1.symm

private theorem group_neg_apply {U : ℝ → H ≃ₗ[ℂ] H} (hU0 : U 0 = 1)
    (hUadd : ∀ s t : ℝ, U (s + t) = U s * U t) (t : ℝ) (f : H) :
    U (-t) (U t f) = f := by
  change (U (-t) * U t) f = f
  rw [← hUadd (-t) t, neg_add_cancel, hU0, one_apply_eq_self]

private theorem group_apply_neg {U : ℝ → H ≃ₗ[ℂ] H} (hU0 : U 0 = 1)
    (hUadd : ∀ s t : ℝ, U (s + t) = U s * U t) (t : ℝ) (f : H) :
    U t (U (-t) f) = f := by
  change (U t * U (-t)) f = f
  rw [← hUadd t (-t), add_neg_cancel, hU0, one_apply_eq_self]

/-- The time-evolved fundamental decomposition $\mathcal{H} = U(t)\mathcal{L}_+ [\dot{+}]
U(t)\mathcal{L}_-$ (`\label{uf15}`, `main.tex:802-807`). -/
def evolvedDecomp (L : FundamentalDecomp B) (U : ℝ → H ≃ₗ[ℂ] H)
    (hU : ∀ t : ℝ, IsFormUnitary B (U t : H →ₗ[ℂ] H)) (t : ℝ) : FundamentalDecomp B where
  posSub := Submodule.map (U t : H →ₗ[ℂ] H) L.posSub
  negSub := Submodule.map (U t : H →ₗ[ℂ] H) L.negSub
  pos_pos := by
    rw [isPositiveSubspace_iff]
    rintro _ ⟨x, hx, rfl⟩ hne
    have hxne : x ≠ 0 := fun h0 ↦ hne (by simp [h0])
    have hform : B ((U t : H →ₗ[ℂ] H) x) ((U t : H →ₗ[ℂ] H) x) = B x x :=
      (isFormUnitary_iff.mp (hU t)).2 x x
    change 0 < (B ((U t : H →ₗ[ℂ] H) x) ((U t : H →ₗ[ℂ] H) x)).re
    rw [hform]
    exact (isPositiveSubspace_iff.mp L.pos_pos) x hx hxne
  neg_neg := by
    rw [isNegativeSubspace_iff]
    rintro _ ⟨x, hx, rfl⟩ hne
    have hxne : x ≠ 0 := fun h0 ↦ hne (by simp [h0])
    have hform : B ((U t : H →ₗ[ℂ] H) x) ((U t : H →ₗ[ℂ] H) x) = B x x :=
      (isFormUnitary_iff.mp (hU t)).2 x x
    change (B ((U t : H →ₗ[ℂ] H) x) ((U t : H →ₗ[ℂ] H) x)).re < 0
    rw [hform]
    exact (isNegativeSubspace_iff.mp L.neg_neg) x hx hxne
  ortho := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [(isFormUnitary_iff.mp (hU t)).2 x y]
    exact L.ortho x hx y hy
  compl := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    constructor
    · rw [eq_bot_iff]
      rintro f ⟨⟨x, hx, hxf⟩, ⟨y, hy, hyf⟩⟩
      change U t x = f at hxf
      change U t y = f at hyf
      have hxy : x = y := (U t).injective (hxf.trans hyf.symm)
      have hx0 : x ∈ L.posSub ⊓ L.negSub := ⟨hx, hxy ▸ hy⟩
      rw [L.compl.disjoint.eq_bot, Submodule.mem_bot] at hx0
      rw [← hxf, hx0, map_zero, Submodule.mem_bot]
    · rw [eq_top_iff]
      intro f _
      rw [Submodule.mem_sup]
      refine ⟨U t (L.posProj ((U t).symm f)), ⟨L.posProj ((U t).symm f), L.posProj_mem _, rfl⟩,
        U t (L.negProj ((U t).symm f)), ⟨L.negProj ((U t).symm f), L.negProj_mem _, rfl⟩, ?_⟩
      rw [← map_add, L.posProj_add_negProj, LinearEquiv.apply_symm_apply]

theorem evolvedDecomp_posSub (L : FundamentalDecomp B) (U : ℝ → H ≃ₗ[ℂ] H)
    (hU : ∀ t : ℝ, IsFormUnitary B (U t : H →ₗ[ℂ] H)) (t : ℝ) :
    (evolvedDecomp L U hU t).posSub = Submodule.map (U t : H →ₗ[ℂ] H) L.posSub := by
  rw [evolvedDecomp]

theorem evolvedDecomp_negSub (L : FundamentalDecomp B) (U : ℝ → H ≃ₗ[ℂ] H)
    (hU : ∀ t : ℝ, IsFormUnitary B (U t : H →ₗ[ℂ] H)) (t : ℝ) :
    (evolvedDecomp L U hU t).negSub = Submodule.map (U t : H →ₗ[ℂ] H) L.negSub := by
  rw [evolvedDecomp]

theorem evolvedDecomp_zero (L : FundamentalDecomp B) (U : ℝ → H ≃ₗ[ℂ] H) (hU0 : U 0 = 1)
    (hU : ∀ t : ℝ, IsFormUnitary B (U t : H →ₗ[ℂ] H)) :
    evolvedDecomp L U hU 0 = L := by
  ext f
  · simp [evolvedDecomp_posSub, hU0]
  · simp [evolvedDecomp_negSub, hU0]

/-- Intertwining identity $J_t U(t) = U(t) J_{\mathcal{L}}$ (`\label{uf20}`, `main.tex:812`). -/
theorem evolvedSymm_comp (L : FundamentalDecomp B) (U : ℝ → H ≃ₗ[ℂ] H)
    (hU : ∀ t : ℝ, IsFormUnitary B (U t : H →ₗ[ℂ] H)) (t : ℝ) :
    (evolvedDecomp L U hU t).toSymm.comp (U t : H →ₗ[ℂ] H) =
      (U t : H →ₗ[ℂ] H).comp L.toSymm := by
  ext f
  let Lt := evolvedDecomp L U hU t
  have hpos_mem : U t (L.posProj f) ∈ Lt.posSub := ⟨L.posProj f, L.posProj_mem f, rfl⟩
  have hneg_mem : U t (L.negProj f) ∈ Lt.negSub := ⟨L.negProj f, L.negProj_mem f, rfl⟩
  have hsplit : U t f = U t (L.posProj f) + U t (L.negProj f) := by
    rw [← map_add, L.posProj_add_negProj]
  have hpos : Lt.posProj (U t f) = U t (L.posProj f) := by
    rw [hsplit, map_add, Lt.posProj_eq_self_of_mem hpos_mem,
      Lt.posProj_eq_zero_of_mem_neg hneg_mem, add_zero]
  have hneg : Lt.negProj (U t f) = U t (L.negProj f) := by
    rw [hsplit, map_add, Lt.negProj_eq_zero_of_mem_pos hpos_mem,
      Lt.negProj_eq_self_of_mem hneg_mem, zero_add]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [Lt.toSymm_apply, hpos, hneg, ← map_sub, L.toSymm_apply]

theorem evolvedSymm_apply_map (L : FundamentalDecomp B) (U : ℝ → H ≃ₗ[ℂ] H)
    (hU : ∀ t : ℝ, IsFormUnitary B (U t : H →ₗ[ℂ] H)) (t : ℝ) (f : H) :
    (evolvedDecomp L U hU t).toSymm (U t f) = U t (L.toSymm f) := by
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe] using
    LinearMap.congr_fun (evolvedSymm_comp L U hU t) f

/-- Identity $\langle U(t) f, U(t) g \rangle_t = \langle f, g \rangle_{\mathcal{L}}$. -/
theorem evolvedDecomp_decompInner_apply (L : FundamentalDecomp B) (U : ℝ → H ≃ₗ[ℂ] H)
    (hU : ∀ t : ℝ, IsFormUnitary B (U t : H →ₗ[ℂ] H)) (t : ℝ) (f g : H) :
    (evolvedDecomp L U hU t).decompInner (U t f) (U t g) = L.decompInner f g := by
  rw [FundamentalDecomp.decompInner_def, evolvedSymm_apply_map]
  have hform := (isFormUnitary_iff.mp (hU t)).2 (L.toSymm f) g
  simp only [LinearEquiv.coe_coe] at hform
  rw [hform, L.decompInner_def]

/-- Isometric norm identity $\|U(t) f\|_t = \|f\|_{\mathcal{L}}$ (`\label{ups14}`,
`main.tex:830`). -/
theorem evolvedDecomp_decompNorm_apply (L : FundamentalDecomp B) (U : ℝ → H ≃ₗ[ℂ] H)
    (hU : ∀ t : ℝ, IsFormUnitary B (U t : H →ₗ[ℂ] H)) (t : ℝ) (f : H) :
    (evolvedDecomp L U hU t).decompNorm (U t f) = L.decompNorm f := by
  rw [FundamentalDecomp.decompNorm_def, evolvedDecomp_decompInner_apply, L.decompNorm_def]

private theorem lemma_new1_all (hB : B.IsSymm) (L : FundamentalDecomp B) (U : ℝ → H ≃ₗ[ℂ] H)
    (hU0 : U 0 = 1) (hUadd : ∀ s t : ℝ, U (s + t) = U s * U t)
    (hU : ∀ t : ℝ, IsFormUnitary B (U t : H →ₗ[ℂ] H)) (t : ℝ) :
    ((∃ C₁ : ℝ, 0 < C₁ ∧ ∀ f : H, L.decompNorm (U t f) ≤ C₁ * L.decompNorm f) ∧
      (∃ C₂ : ℝ, 0 < C₂ ∧ ∀ f : H, L.decompNorm (U (-t) f) ≤ C₂ * L.decompNorm f)) ↔
      EquivalentDecompNorms L (evolvedDecomp L U hU t) := by
  constructor
  · rintro ⟨⟨C₁, hC₁, h1⟩, ⟨C₂, hC₂, h2⟩⟩
    have hbd : ∃ C : ℝ, 0 < C ∧ ∀ f : H,
        L.decompNorm ((evolvedDecomp L U hU t).toSymm f) ≤ C * L.decompNorm f := by
      refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun f ↦ ?_⟩
      have hjt : (evolvedDecomp L U hU t).toSymm f = U t (L.toSymm (U (-t) f)) := by
        calc (evolvedDecomp L U hU t).toSymm f
            = (evolvedDecomp L U hU t).toSymm (U t (U (-t) f)) := by
                rw [group_apply_neg hU0 hUadd]
          _ = U t (L.toSymm (U (-t) f)) := evolvedSymm_apply_map L U hU t (U (-t) f)
      rw [hjt]
      calc L.decompNorm (U t (L.toSymm (U (-t) f)))
          ≤ C₁ * L.decompNorm (L.toSymm (U (-t) f)) := h1 _
        _ = C₁ * L.decompNorm (U (-t) f) := by rw [L.decompNorm_toSymm hB]
        _ ≤ C₁ * (C₂ * L.decompNorm f) := mul_le_mul_of_nonneg_left (h2 f) hC₁.le
        _ = (C₁ * C₂) * L.decompNorm f := (mul_assoc _ _ _).symm
    exact ((ups131b_tfae hB L (evolvedDecomp L U hU t)).out 2 1).mp hbd
  · intro heq
    rw [equivalentDecompNorms_iff] at heq
    obtain ⟨⟨α₁, hα₁, h₁⟩, ⟨α₂, hα₂, h₂⟩⟩ := heq
    refine ⟨⟨α₁, hα₁, fun f ↦ ?_⟩, ⟨α₂, hα₂, fun f ↦ ?_⟩⟩
    · calc L.decompNorm (U t f) ≤ α₁ * (evolvedDecomp L U hU t).decompNorm (U t f) := h₁ _
        _ = α₁ * L.decompNorm f := by rw [evolvedDecomp_decompNorm_apply]
    · calc L.decompNorm (U (-t) f) = (evolvedDecomp L U hU t).decompNorm (U t (U (-t) f)) :=
          (evolvedDecomp_decompNorm_apply L U hU t (U (-t) f)).symm
        _ = (evolvedDecomp L U hU t).decompNorm f := by rw [group_apply_neg hU0 hUadd]
        _ ≤ α₂ * L.decompNorm f := h₂ f

/-- Lemma `new1` (`main.tex:814-847`): for `t ≠ 0`, boundedness of `U(t)` and `U(-t)` in
`DecompSpace hB L` is equivalent to `EquivalentDecompNorms L (evolvedDecomp L U hU t)`. -/
theorem lemma_new1 (hB : B.IsSymm) (L : FundamentalDecomp B) (U : ℝ → H ≃ₗ[ℂ] H)
    (hU0 : U 0 = 1) (hUadd : ∀ s t : ℝ, U (s + t) = U s * U t)
    (hU : ∀ t : ℝ, IsFormUnitary B (U t : H →ₗ[ℂ] H)) (t : ℝ) (_ht : t ≠ 0) :
    ((∃ C₁ : ℝ, 0 < C₁ ∧ ∀ f : H, L.decompNorm (U t f) ≤ C₁ * L.decompNorm f) ∧
      (∃ C₂ : ℝ, 0 < C₂ ∧ ∀ f : H, L.decompNorm (U (-t) f) ≤ C₂ * L.decompNorm f)) ↔
      EquivalentDecompNorms L (evolvedDecomp L U hU t) :=
  lemma_new1_all hB L U hU0 hUadd hU t

/-- Corollary `uf64b` (`main.tex:852-858`): if every `J_t` (`t > 0`) is bounded in
`DecompSpace hB L`, then every `U(t)` (`t ∈ ℝ`) is bounded in `DecompSpace hB L`. -/
theorem cor_uf64b (hB : B.IsSymm) (L : FundamentalDecomp B) (U : ℝ → H ≃ₗ[ℂ] H)
    (hU0 : U 0 = 1) (hUadd : ∀ s t : ℝ, U (s + t) = U s * U t)
    (hU : ∀ t : ℝ, IsFormUnitary B (U t : H →ₗ[ℂ] H))
    (hJt : ∀ t : ℝ, 0 < t →
      ∃ C : ℝ, 0 < C ∧ ∀ f : H, L.decompNorm ((evolvedDecomp L U hU t).toSymm f) ≤
        C * L.decompNorm f)
    (t : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : H, L.decompNorm (U t f) ≤ C * L.decompNorm f := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have heq : EquivalentDecompNorms L (evolvedDecomp L U hU (-t)) :=
      ((ups131b_tfae hB L (evolvedDecomp L U hU (-t))).out 2 1).mp (hJt (-t) (neg_pos.mpr ht))
    have hbd := ((lemma_new1_all hB L U hU0 hUadd hU (-t)).mpr heq).2
    simpa only [neg_neg] using hbd
  · refine ⟨1, zero_lt_one, fun f ↦ ?_⟩
    rw [hU0, one_apply_eq_self, one_mul]
  · have heq : EquivalentDecompNorms L (evolvedDecomp L U hU t) :=
      ((ups131b_tfae hB L (evolvedDecomp L U hU t)).out 2 1).mp (hJt t ht)
    exact ((lemma_new1_all hB L U hU0 hUadd hU t).mpr heq).1

private def unitaryGroupExtCLM (hB : B.IsSymm) (L : FundamentalDecomp B) (U : ℝ → H ≃ₗ[ℂ] H)
    (hU0 : U 0 = 1) (hUadd : ∀ s t : ℝ, U (s + t) = U s * U t)
    (hU : ∀ t : ℝ, IsFormUnitary B (U t : H →ₗ[ℂ] H))
    (hJt : ∀ t : ℝ, 0 < t →
      ∃ C : ℝ, 0 < C ∧ ∀ f : H, L.decompNorm ((evolvedDecomp L U hU t).toSymm f) ≤
        C * L.decompNorm f)
    (t : ℝ) : DecompExt hB L →L[ℂ] DecompExt hB L :=
  have hbd := cor_uf64b hB L U hU0 hUadd hU hJt t
  let T : DecompSpace hB L →ₗ[ℂ] DecompExt hB L :=
    (decompEmbed hB L).comp
      ((U t : H →ₗ[ℂ] H).comp (DecompSpace.equiv (hB := hB) (L := L)).symm.toLinearMap)
  (T.mkContinuous (Classical.choose hbd) fun u ↦ by
    have hspec := (Classical.choose_spec hbd).2 u.val
    simpa only [T, LinearMap.comp_apply, LinearEquiv.coe_coe, DecompSpace.equiv_symm_apply,
      norm_decompEmbed, DecompSpace.norm_eq] using hspec).fromCompletion

private theorem unitaryGroupExtCLM_decompEmbed (hB : B.IsSymm) (L : FundamentalDecomp B)
    (U : ℝ → H ≃ₗ[ℂ] H) (hU0 : U 0 = 1) (hUadd : ∀ s t : ℝ, U (s + t) = U s * U t)
    (hU : ∀ t : ℝ, IsFormUnitary B (U t : H →ₗ[ℂ] H))
    (hJt : ∀ t : ℝ, 0 < t →
      ∃ C : ℝ, 0 < C ∧ ∀ f : H, L.decompNorm ((evolvedDecomp L U hU t).toSymm f) ≤
        C * L.decompNorm f)
    (t : ℝ) (f : H) :
    unitaryGroupExtCLM hB L U hU0 hUadd hU hJt t (decompEmbed hB L f) =
      decompEmbed hB L (U t f) := by
  rw [unitaryGroupExtCLM, decompEmbed_apply, ContinuousLinearMap.fromCompletion_apply_coe,
    LinearMap.mkContinuous_apply]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, DecompSpace.equiv_symm_apply]

/-- Continuous extension $U_{ext}$ (`main.tex:869-870`) of `U` to `DecompExt hB L` under the
hypotheses of `cor_uf64b`. -/
def unitaryGroupExt (hB : B.IsSymm) (L : FundamentalDecomp B) (U : ℝ → H ≃ₗ[ℂ] H)
    (hU0 : U 0 = 1) (hUadd : ∀ s t : ℝ, U (s + t) = U s * U t)
    (hU : ∀ t : ℝ, IsFormUnitary B (U t : H →ₗ[ℂ] H))
    (hJt : ∀ t : ℝ, 0 < t →
      ∃ C : ℝ, 0 < C ∧ ∀ f : H, L.decompNorm ((evolvedDecomp L U hU t).toSymm f) ≤
        C * L.decompNorm f)
    (t : ℝ) : DecompExt hB L ≃L[ℂ] DecompExt hB L :=
  ContinuousLinearEquiv.equivOfInverse
    (unitaryGroupExtCLM hB L U hU0 hUadd hU hJt t)
    (unitaryGroupExtCLM hB L U hU0 hUadd hU hJt (-t))
    (fun u ↦ by
      refine (denseRange_decompEmbed hB L).induction ?_ (isClosed_eq (by fun_prop) continuous_id) u
      rintro _ ⟨f, rfl⟩
      simp only [unitaryGroupExtCLM_decompEmbed, group_neg_apply hU0 hUadd])
    (fun u ↦ by
      refine (denseRange_decompEmbed hB L).induction ?_ (isClosed_eq (by fun_prop) continuous_id) u
      rintro _ ⟨f, rfl⟩
      simp only [unitaryGroupExtCLM_decompEmbed, group_apply_neg hU0 hUadd])

@[simp]
theorem unitaryGroupExt_decompEmbed (hB : B.IsSymm) (L : FundamentalDecomp B)
    (U : ℝ → H ≃ₗ[ℂ] H) (hU0 : U 0 = 1) (hUadd : ∀ s t : ℝ, U (s + t) = U s * U t)
    (hU : ∀ t : ℝ, IsFormUnitary B (U t : H →ₗ[ℂ] H))
    (hJt : ∀ t : ℝ, 0 < t →
      ∃ C : ℝ, 0 < C ∧ ∀ f : H, L.decompNorm ((evolvedDecomp L U hU t).toSymm f) ≤
        C * L.decompNorm f)
    (t : ℝ) (f : H) :
    unitaryGroupExt hB L U hU0 hUadd hU hJt t (decompEmbed hB L f) = decompEmbed hB L (U t f) :=
  unitaryGroupExtCLM_decompEmbed hB L U hU0 hUadd hU hJt t f

@[simp]
theorem unitaryGroupExt_symm (hB : B.IsSymm) (L : FundamentalDecomp B)
    (U : ℝ → H ≃ₗ[ℂ] H) (hU0 : U 0 = 1) (hUadd : ∀ s t : ℝ, U (s + t) = U s * U t)
    (hU : ∀ t : ℝ, IsFormUnitary B (U t : H →ₗ[ℂ] H))
    (hJt : ∀ t : ℝ, 0 < t →
      ∃ C : ℝ, 0 < C ∧ ∀ f : H, L.decompNorm ((evolvedDecomp L U hU t).toSymm f) ≤
        C * L.decompNorm f)
    (t : ℝ) :
    (unitaryGroupExt hB L U hU0 hUadd hU hJt t).symm =
      unitaryGroupExt hB L U hU0 hUadd hU hJt (-t) := by
  ext u; rfl

@[simp]
theorem unitaryGroupExt_zero (hB : B.IsSymm) (L : FundamentalDecomp B)
    (U : ℝ → H ≃ₗ[ℂ] H) (hU0 : U 0 = 1) (hUadd : ∀ s t : ℝ, U (s + t) = U s * U t)
    (hU : ∀ t : ℝ, IsFormUnitary B (U t : H →ₗ[ℂ] H))
    (hJt : ∀ t : ℝ, 0 < t →
      ∃ C : ℝ, 0 < C ∧ ∀ f : H, L.decompNorm ((evolvedDecomp L U hU t).toSymm f) ≤
        C * L.decompNorm f) :
    (unitaryGroupExt hB L U hU0 hUadd hU hJt 0 : DecompExt hB L →L[ℂ] DecompExt hB L) =
      ContinuousLinearMap.id ℂ (DecompExt hB L) := by
  ext u
  refine (denseRange_decompEmbed hB L).induction ?_ (isClosed_eq (by fun_prop) continuous_id) u
  rintro _ ⟨f, rfl⟩
  simp only [ContinuousLinearEquiv.coe_coe, unitaryGroupExt_decompEmbed, hU0,
    one_apply_eq_self, ContinuousLinearMap.id_apply]

theorem unitaryGroupExt_add (hB : B.IsSymm) (L : FundamentalDecomp B)
    (U : ℝ → H ≃ₗ[ℂ] H) (hU0 : U 0 = 1) (hUadd : ∀ s t : ℝ, U (s + t) = U s * U t)
    (hU : ∀ t : ℝ, IsFormUnitary B (U t : H →ₗ[ℂ] H))
    (hJt : ∀ t : ℝ, 0 < t →
      ∃ C : ℝ, 0 < C ∧ ∀ f : H, L.decompNorm ((evolvedDecomp L U hU t).toSymm f) ≤
        C * L.decompNorm f)
    (s t : ℝ) :
    (unitaryGroupExt hB L U hU0 hUadd hU hJt (s + t) : DecompExt hB L →L[ℂ] DecompExt hB L) =
      (unitaryGroupExt hB L U hU0 hUadd hU hJt s : DecompExt hB L →L[ℂ] DecompExt hB L).comp
        (unitaryGroupExt hB L U hU0 hUadd hU hJt t : DecompExt hB L →L[ℂ] DecompExt hB L) := by
  ext u
  refine (denseRange_decompEmbed hB L).induction ?_ (isClosed_eq (by fun_prop) (by fun_prop)) u
  rintro _ ⟨f, rfl⟩
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.comp_apply,
    unitaryGroupExt_decompEmbed, hUadd s t, mul_apply_eq_comp]

theorem unitaryGroupExt_add_apply (hB : B.IsSymm) (L : FundamentalDecomp B)
    (U : ℝ → H ≃ₗ[ℂ] H) (hU0 : U 0 = 1) (hUadd : ∀ s t : ℝ, U (s + t) = U s * U t)
    (hU : ∀ t : ℝ, IsFormUnitary B (U t : H →ₗ[ℂ] H))
    (hJt : ∀ t : ℝ, 0 < t →
      ∃ C : ℝ, 0 < C ∧ ∀ f : H, L.decompNorm ((evolvedDecomp L U hU t).toSymm f) ≤
        C * L.decompNorm f)
    (s t : ℝ) (u : DecompExt hB L) :
    unitaryGroupExt hB L U hU0 hUadd hU hJt (s + t) u =
      unitaryGroupExt hB L U hU0 hUadd hU hJt s
        (unitaryGroupExt hB L U hU0 hUadd hU hJt t u) := by
  simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.comp_apply] using
    DFunLike.congr_fun (unitaryGroupExt_add hB L U hU0 hUadd hU hJt s t) u

theorem unitaryGroupExt_preserves_form (hB : B.IsSymm) (L : FundamentalDecomp B)
    (U : ℝ → H ≃ₗ[ℂ] H) (hU0 : U 0 = 1) (hUadd : ∀ s t : ℝ, U (s + t) = U s * U t)
    (hU : ∀ t : ℝ, IsFormUnitary B (U t : H →ₗ[ℂ] H))
    (hJt : ∀ t : ℝ, 0 < t →
      ∃ C : ℝ, 0 < C ∧ ∀ f : H, L.decompNorm ((evolvedDecomp L U hU t).toSymm f) ≤
        C * L.decompNorm f)
    (t : ℝ) (u v : DecompExt hB L) :
    ⟪symmExtCLM hB L (unitaryGroupExt hB L U hU0 hUadd hU hJt t u),
        unitaryGroupExt hB L U hU0 hUadd hU hJt t v⟫_ℂ =
      ⟪symmExtCLM hB L u, v⟫_ℂ := by
  let Ut := (unitaryGroupExt hB L U hU0 hUadd hU hJt t : DecompExt hB L →L[ℂ] DecompExt hB L)
  refine clm_inner_eq_of_denseRange ((symmExtCLM hB L).comp Ut) Ut (symmExtCLM hB L)
    (.id ℂ _) (fun f g ↦ ?_) u v
  simp only [Ut, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearMap.id_apply, unitaryGroupExt_decompEmbed,
    ← form_eq_inner_symmExtCLM hB L]
  exact (isFormUnitary_iff.mp (hU t)).2 f g

theorem kreinAdjoint_unitaryGroupExt (hB : B.IsSymm) (L : FundamentalDecomp B)
    (U : ℝ → H ≃ₗ[ℂ] H) (hU0 : U 0 = 1) (hUadd : ∀ s t : ℝ, U (s + t) = U s * U t)
    (hU : ∀ t : ℝ, IsFormUnitary B (U t : H →ₗ[ℂ] H))
    (hJt : ∀ t : ℝ, 0 < t →
      ∃ C : ℝ, 0 < C ∧ ∀ f : H, L.decompNorm ((evolvedDecomp L U hU t).toSymm f) ≤
        C * L.decompNorm f)
    (t : ℝ) :
    kreinAdjoint (symmExtCLM hB L)
        (unitaryGroupExt hB L U hU0 hUadd hU hJt t : DecompExt hB L →L[ℂ] DecompExt hB L) =
      (unitaryGroupExt hB L U hU0 hUadd hU hJt (-t) : DecompExt hB L →L[ℂ] DecompExt hB L) := by
  ext u
  let Ut := (unitaryGroupExt hB L U hU0 hUadd hU hJt t : DecompExt hB L →L[ℂ] DecompExt hB L)
  have h1 : symmExtCLM hB L (kreinAdjoint (symmExtCLM hB L) Ut u) =
      symmExtCLM hB L
        ((unitaryGroupExt hB L U hU0 hUadd hU hJt (-t) :
          DecompExt hB L →L[ℂ] DecompExt hB L) u) := by
    refine ext_inner_right ℂ fun v ↦ ?_
    rw [kreinAdjoint_apply, symmExtCLM_involutive, ContinuousLinearMap.adjoint_inner_left]
    change ⟪symmExtCLM hB L u, Ut v⟫_ℂ =
      ⟪symmExtCLM hB L (unitaryGroupExt hB L U hU0 hUadd hU hJt (-t) u), v⟫_ℂ
    have hu : u = unitaryGroupExt hB L U hU0 hUadd hU hJt t
        (unitaryGroupExt hB L U hU0 hUadd hU hJt (-t) u) := by
      rw [← unitaryGroupExt_add_apply, add_neg_cancel]
      have hz := DFunLike.congr_fun (unitaryGroupExt_zero hB L U hU0 hUadd hU hJt) u
      simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.id_apply] using hz.symm
    conv_lhs => lhs; rhs; rw [hu]
    exact unitaryGroupExt_preserves_form hB L U hU0 hUadd hU hJt t
      (unitaryGroupExt hB L U hU0 hUadd hU hJt (-t) u) v
  simpa only [symmExtCLM_involutive, Ut] using congrArg (symmExtCLM hB L) h1

theorem norm_unitaryGroupExt_neg (hB : B.IsSymm) (L : FundamentalDecomp B)
    (U : ℝ → H ≃ₗ[ℂ] H) (hU0 : U 0 = 1) (hUadd : ∀ s t : ℝ, U (s + t) = U s * U t)
    (hU : ∀ t : ℝ, IsFormUnitary B (U t : H →ₗ[ℂ] H))
    (hJt : ∀ t : ℝ, 0 < t →
      ∃ C : ℝ, 0 < C ∧ ∀ f : H, L.decompNorm ((evolvedDecomp L U hU t).toSymm f) ≤
        C * L.decompNorm f)
    (t : ℝ) :
    ‖(unitaryGroupExt hB L U hU0 hUadd hU hJt (-t) : DecompExt hB L →L[ℂ] DecompExt hB L)‖ =
      ‖(unitaryGroupExt hB L U hU0 hUadd hU hJt t : DecompExt hB L →L[ℂ] DecompExt hB L)‖ := by
  rw [← kreinAdjoint_unitaryGroupExt hB L U hU0 hUadd hU hJt t,
    (isFundamentalSymmetry_symmExtCLM hB L).norm_kreinAdjoint]

end EvolvedDecompositions

section PropositionUf50

variable {H : Type*} [AddCommGroup H] [Module ℂ H] {B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ}

private theorem equivalentDecompNorms_evolved (hB : B.IsSymm) (L : FundamentalDecomp B)
    (U : ℝ → H ≃ₗ[ℂ] H) (hU0 : U 0 = 1) (hUadd : ∀ s t : ℝ, U (s + t) = U s * U t)
    (hU : ∀ t : ℝ, IsFormUnitary B (U t : H →ₗ[ℂ] H))
    (hJt : ∀ t : ℝ, 0 < t →
      ∃ C : ℝ, 0 < C ∧ ∀ f : H, L.decompNorm ((evolvedDecomp L U hU t).toSymm f) ≤
        C * L.decompNorm f)
    (t : ℝ) : EquivalentDecompNorms L (evolvedDecomp L U hU t) :=
  (lemma_new1_all hB L U hU0 hUadd hU t).mp
    ⟨cor_uf64b hB L U hU0 hUadd hU hJt t, cor_uf64b hB L U hU0 hUadd hU hJt (-t)⟩

private theorem isSelfAdjoint_exp_of_isSelfAdjoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {T : E →L[ℂ] E} (hT : IsSelfAdjoint T) :
    IsSelfAdjoint (NormedSpace.exp T) := by
  rw [← CFC.real_exp_eq_normedSpace_exp hT]
  exact cfc_predicate Real.exp T

private theorem exp_half_polarLogOp_norm_apply (hB : B.IsSymm) (L : FundamentalDecomp B)
    (U : ℝ → H ≃ₗ[ℂ] H) (hU0 : U 0 = 1) (hUadd : ∀ s t : ℝ, U (s + t) = U s * U t)
    (hU : ∀ t : ℝ, IsFormUnitary B (U t : H →ₗ[ℂ] H))
    (hJt : ∀ t : ℝ, 0 < t →
      ∃ C : ℝ, 0 < C ∧ ∀ f : H, L.decompNorm ((evolvedDecomp L U hU t).toSymm f) ≤
        C * L.decompNorm f)
    (t : ℝ) (hLM : EquivalentDecompNorms L (evolvedDecomp L U hU t)) (u : DecompExt hB L) :
    ‖NormedSpace.exp ((1 / 2 : ℝ) • polarLogOp hB L (evolvedDecomp L U hU t) hLM)
        (unitaryGroupExt hB L U hU0 hUadd hU hJt t u)‖ = ‖u‖ := by
  let +nondep : NormedAlgebra ℚ (DecompExt hB L →L[ℂ] DecompExt hB L) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  let Lt := evolvedDecomp L U hU t
  let Q_t := polarLogOp hB L Lt hLM
  let J_t := symmExtOther hB L Lt (hLM.bounded_symm_left hB)
  let J_L := symmExtCLM hB L
  let Ut := (unitaryGroupExt hB L U hU0 hUadd hU hJt t : DecompExt hB L →L[ℂ] DecompExt hB L)
  let E_pos := NormedSpace.exp ((1 / 2 : ℝ) • Q_t)
  have hQ_sa : IsSelfAdjoint Q_t := isSelfAdjoint_polarLogOp hB L Lt hLM
  have hE_pos_sa : IsSelfAdjoint E_pos := by
    refine isSelfAdjoint_exp_of_isSelfAdjoint ?_
    rw [show (1 / 2 : ℝ) • Q_t = ((1 / 2 : ℝ) : ℂ) • Q_t from rfl]
    exact IsSelfAdjoint.smul (by simp [IsSelfAdjoint]) hQ_sa
  have hE_mul_self : E_pos * E_pos = NormedSpace.exp Q_t := by
    dsimp only [E_pos]
    rw [← NormedSpace.exp_add_of_commute (Commute.refl _), ← two_smul ℝ, smul_smul]
    norm_num
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖E_pos (Ut u)‖ ^ 2 = ‖u‖ ^ 2
  have h1 : ‖E_pos (Ut u)‖ ^ 2 = (⟪E_pos (Ut u), E_pos (Ut u)⟫_ℂ).re := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ)]; rfl
  have h2 : ⟪E_pos (Ut u), E_pos (Ut u)⟫_ℂ = ⟪Ut u, (J_L.comp J_t) (Ut u)⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, hE_pos_sa.adjoint_eq]
    change ⟪Ut u, (E_pos * E_pos) (Ut u)⟫_ℂ = _
    rw [hE_mul_self, exp_polarLogOp]
  have h3 : ⟪Ut u, (J_L.comp J_t) (Ut u)⟫_ℂ = ⟪u, u⟫_ℂ := by
    refine clm_inner_eq_of_denseRange Ut ((J_L.comp J_t).comp Ut) (.id ℂ _) (.id ℂ _)
      (fun f g ↦ ?_) u u
    simp only [Ut, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearMap.id_apply, unitaryGroupExt_decompEmbed, J_L, J_t,
      ← metricOp_apply, inner_metricOp_decompEmbed, inner_decompEmbed]
    exact evolvedDecomp_decompInner_apply L U hU t f g
  rw [h1, h2, h3, ← RCLike.re_to_complex, ← norm_sq_eq_re_inner (𝕜 := ℂ)]

/-- Proposition `uf50` (`main.tex:876-913`): each operator `U_ext t` admits a Krein polar
factorization `U_ext t = exp (-((1/2 : ℝ) • Q_t)) ∘L Y_t` with `Q_t` bounded self-adjoint
anticommuting with `J_L` and `Y_t` unitary commuting with `J_L`. -/
theorem prop_uf50 (hB : B.IsSymm) (L : FundamentalDecomp B) (U : ℝ → H ≃ₗ[ℂ] H)
    (hU0 : U 0 = 1) (hUadd : ∀ s t : ℝ, U (s + t) = U s * U t)
    (hU : ∀ t : ℝ, IsFormUnitary B (U t : H →ₗ[ℂ] H))
    (hJt : ∀ t : ℝ, 0 < t →
      ∃ C : ℝ, 0 < C ∧ ∀ f : H, L.decompNorm ((evolvedDecomp L U hU t).toSymm f) ≤
        C * L.decompNorm f)
    (t : ℝ) :
    ∃ (Q_t : DecompExt hB L →L[ℂ] DecompExt hB L)
      (Y_t : DecompExt hB L ≃ₗᵢ[ℂ] DecompExt hB L),
      IsSelfAdjoint Q_t ∧
      (unitaryGroupExt hB L U hU0 hUadd hU hJt t : DecompExt hB L →L[ℂ] DecompExt hB L) =
        (NormedSpace.exp (-((1 / 2 : ℝ) • Q_t))).comp
          (Y_t : DecompExt hB L →L[ℂ] DecompExt hB L) ∧
      (symmExtCLM hB L).comp Q_t = -(Q_t.comp (symmExtCLM hB L)) ∧
      (symmExtCLM hB L).comp (Y_t : DecompExt hB L →L[ℂ] DecompExt hB L) =
        (Y_t : DecompExt hB L →L[ℂ] DecompExt hB L).comp (symmExtCLM hB L) := by
  let +nondep : NormedAlgebra ℚ (DecompExt hB L →L[ℂ] DecompExt hB L) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  let Lt := evolvedDecomp L U hU t
  have hLM := equivalentDecompNorms_evolved hB L U hU0 hUadd hU hJt t
  have hbd := hLM.bounded_symm_left hB
  let Q_t := polarLogOp hB L Lt hLM
  let J_t := symmExtOther hB L Lt hbd
  let J_L := symmExtCLM hB L
  let Ut := (unitaryGroupExt hB L U hU0 hUadd hU hJt t : DecompExt hB L →L[ℂ] DecompExt hB L)
  have hQ_sa : IsSelfAdjoint Q_t := isSelfAdjoint_polarLogOp hB L Lt hLM
  let E_pos : DecompExt hB L →L[ℂ] DecompExt hB L := NormedSpace.exp ((1 / 2 : ℝ) • Q_t)
  let E_neg : DecompExt hB L →L[ℂ] DecompExt hB L := NormedSpace.exp (-((1 / 2 : ℝ) • Q_t))
  have hE_mul_self : E_pos * E_pos = NormedSpace.exp Q_t := by
    dsimp only [E_pos]
    rw [← NormedSpace.exp_add_of_commute (Commute.refl _), ← two_smul ℝ, smul_smul]
    norm_num
  have hE_neg_pos : E_neg * E_pos = 1 := by
    dsimp only [E_neg, E_pos]
    rw [← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl ((1 / 2 : ℝ) • Q_t))),
      neg_add_cancel, NormedSpace.exp_zero]
  have hE_pos_neg : E_pos * E_neg = 1 := by
    dsimp only [E_neg, E_pos]
    rw [← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl ((1 / 2 : ℝ) • Q_t))),
      add_neg_cancel, NormedSpace.exp_zero]
  let Y_clm : DecompExt hB L →L[ℂ] DecompExt hB L := E_pos.comp Ut
  have hY_norm : ∀ u : DecompExt hB L, ‖Y_clm u‖ = ‖u‖ :=
    exp_half_polarLogOp_norm_apply hB L U hU0 hUadd hU hJt t hLM
  let Um := (unitaryGroupExt hB L U hU0 hUadd hU hJt (-t) : DecompExt hB L →L[ℂ] DecompExt hB L)
  have hUm_Ut : Um.comp Ut = ContinuousLinearMap.id ℂ _ := by
    rw [← unitaryGroupExt_add, neg_add_cancel, unitaryGroupExt_zero]
  have hUt_Um : Ut.comp Um = ContinuousLinearMap.id ℂ _ := by
    rw [← unitaryGroupExt_add, add_neg_cancel, unitaryGroupExt_zero]
  let Y_t : DecompExt hB L ≃ₗᵢ[ℂ] DecompExt hB L :=
    { toLinearEquiv :=
        { Y_clm.toLinearMap with
          invFun := Um.comp E_neg
          left_inv := fun u ↦ by
            change Um (E_neg (E_pos (Ut u))) = u
            conv_lhs => rhs; rw [← mul_apply_eq_comp, hE_neg_pos, one_apply_eq_self]
            exact DFunLike.congr_fun hUm_Ut u
          right_inv := fun u ↦ by
            change E_pos (Ut (Um (E_neg u))) = u
            have h1 : Ut (Um (E_neg u)) = E_neg u := DFunLike.congr_fun hUt_Um (E_neg u)
            rw [h1, ← mul_apply_eq_comp, hE_pos_neg, one_apply_eq_self] }
      norm_map' := hY_norm }
  have hUt_eq : Ut = E_neg.comp (Y_t : DecompExt hB L →L[ℂ] DecompExt hB L) := by
    ext u
    change Ut u = E_neg (E_pos (Ut u))
    rw [← mul_apply_eq_comp, hE_neg_pos, one_apply_eq_self]
  have hJt_Ut : J_t.comp Ut = Ut.comp J_L := by
    ext u
    refine (denseRange_decompEmbed hB L).induction ?_ (isClosed_eq (by fun_prop) (by fun_prop)) u
    rintro _ ⟨f, rfl⟩
    simp only [Ut, J_t, J_L, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      unitaryGroupExt_decompEmbed, symmExtOther_decompEmbed, symmExtCLM_decompEmbed]
    rw [evolvedSymm_apply_map]
  have hJL_Q : J_L.comp Q_t = -(Q_t.comp J_L) := symmExtCLM_comp_polarLogOp hB L Lt hLM
  have hJL_E_pos : J_L.comp E_pos = E_neg.comp J_L := by
    let e := symmExt hB L
    have heQ : e.conjStarAlgEquiv ((1 / 2 : ℝ) • Q_t) = -((1 / 2 : ℝ) • Q_t) := by
      rw [show (1 / 2 : ℝ) • Q_t = ((1 / 2 : ℝ) : ℂ) • Q_t from rfl, map_smul]
      ext u
      dsimp only [e]
      simp only [LinearIsometryEquiv.conjStarAlgEquiv_apply, symmExt_symm, smul_apply,
        ContinuousLinearMap.comp_apply, neg_apply]
      change ((1 / 2 : ℝ) : ℂ) •
          ((symmExt hB L : DecompExt hB L →L[ℂ] DecompExt hB L)
            (Q_t ((symmExt hB L : DecompExt hB L →L[ℂ] DecompExt hB L) u))) =
        -(((1 / 2 : ℝ) : ℂ) • Q_t u)
      rw [← symmExtCLM_def]
      have h1 := DFunLike.congr_fun hJL_Q (J_L u)
      simp only [ContinuousLinearMap.comp_apply, neg_apply] at h1
      change ((1 / 2 : ℝ) : ℂ) • J_L (Q_t (J_L u)) = -(((1 / 2 : ℝ) : ℂ) • Q_t u)
      rw [h1, symmExtCLM_involutive, smul_neg]
    have hconj : e.conjStarAlgEquiv E_pos = E_neg := by
      dsimp only [E_pos, E_neg]
      rw [NormedSpace.map_exp e.conjStarAlgEquiv e.continuous_conjStarAlgEquiv, heQ]
    ext u
    have hpt := DFunLike.congr_fun hconj (J_L u)
    dsimp only [e] at hpt
    simp only [LinearIsometryEquiv.conjStarAlgEquiv_apply, symmExt_symm,
      ContinuousLinearMap.comp_apply] at hpt
    change (symmExt hB L : DecompExt hB L →L[ℂ] DecompExt hB L)
        (E_pos ((symmExt hB L : DecompExt hB L →L[ℂ] DecompExt hB L) (J_L u))) =
      E_neg (J_L u) at hpt
    rw [← symmExtCLM_def] at hpt
    change J_L (E_pos (J_L (J_L u))) = E_neg (J_L u) at hpt
    rwa [symmExtCLM_involutive] at hpt
  have hJL_Y : J_L.comp (Y_t : DecompExt hB L →L[ℂ] DecompExt hB L) =
      (Y_t : DecompExt hB L →L[ℂ] DecompExt hB L).comp J_L := by
    change J_L.comp (E_pos.comp Ut) = (E_pos.comp Ut).comp J_L
    calc J_L.comp (E_pos.comp Ut) = (J_L.comp E_pos).comp Ut :=
          (ContinuousLinearMap.comp_assoc _ _ _).symm
      _ = (E_neg.comp J_L).comp Ut := by rw [hJL_E_pos]
      _ = E_neg.comp (J_L.comp ((J_t.comp J_t).comp Ut)) := by
          rw [symmExtOther_comp_self, ContinuousLinearMap.id_comp,
            ContinuousLinearMap.comp_assoc]
      _ = E_neg.comp ((J_L.comp J_t).comp (J_t.comp Ut)) := by
          rw [ContinuousLinearMap.comp_assoc J_t J_t Ut,
            ← ContinuousLinearMap.comp_assoc J_L J_t (J_t.comp Ut)]
      _ = E_neg.comp ((E_pos.comp E_pos).comp (Ut.comp J_L)) := by
          rw [← exp_polarLogOp hB L Lt hLM, ← hE_mul_self, ContinuousLinearMap.mul_def, hJt_Ut]
      _ = ((E_neg.comp E_pos).comp E_pos).comp (Ut.comp J_L) := by
          simp only [ContinuousLinearMap.comp_assoc]
      _ = (E_pos.comp Ut).comp J_L := by
          rw [← ContinuousLinearMap.mul_def E_neg E_pos, hE_neg_pos, ContinuousLinearMap.one_def,
            ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_assoc]
  exact ⟨Q_t, Y_t, hQ_sa, hUt_eq, hJL_Q, hJL_Y⟩

theorem norm_unitaryGroupExt_le_sqrt (hB : B.IsSymm) (L : FundamentalDecomp B)
    (U : ℝ → H ≃ₗ[ℂ] H) (hU0 : U 0 = 1) (hUadd : ∀ s t : ℝ, U (s + t) = U s * U t)
    (hU : ∀ t : ℝ, IsFormUnitary B (U t : H →ₗ[ℂ] H))
    {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ t : ℝ, 0 < t → ∀ f : H,
      L.decompNorm ((evolvedDecomp L U hU t).toSymm f) ≤ c * L.decompNorm f)
    (t : ℝ) :
    ‖(unitaryGroupExt hB L U hU0 hUadd hU (fun s hs ↦ ⟨c, hc0, hc s hs⟩) t :
        DecompExt hB L →L[ℂ] DecompExt hB L)‖ ≤ Real.sqrt c := by
  let hJt : ∀ s : ℝ, 0 < s → ∃ C : ℝ, 0 < C ∧ ∀ f : H,
      L.decompNorm ((evolvedDecomp L U hU s).toSymm f) ≤ C * L.decompNorm f :=
    fun s hs ↦ ⟨c, hc0, hc s hs⟩
  have hpos : ∀ s : ℝ, 0 < s →
      ‖(unitaryGroupExt hB L U hU0 hUadd hU hJt s :
        DecompExt hB L →L[ℂ] DecompExt hB L)‖ ≤ Real.sqrt c := fun s hs ↦ by
    let +nondep : NormedAlgebra ℚ (DecompExt hB L →L[ℂ] DecompExt hB L) :=
      NormedAlgebra.restrictScalars ℚ ℂ _
    let Ls := evolvedDecomp L U hU s
    have hLM := equivalentDecompNorms_evolved hB L U hU0 hUadd hU hJt s
    let Q := polarLogOp hB L Ls hLM
    have hQ_sa : IsSelfAdjoint Q := isSelfAdjoint_polarLogOp hB L Ls hLM
    have hQ_half_sa : IsSelfAdjoint (-((1 / 2 : ℝ) • Q)) := by
      rw [show -((1 / 2 : ℝ) • Q) = -(((1 / 2 : ℝ) : ℂ) • Q) from rfl]
      exact (IsSelfAdjoint.smul (by simp [IsSelfAdjoint]) hQ_sa).neg
    let T : DecompExt hB L →L[ℂ] DecompExt hB L := NormedSpace.exp (-((1 / 2 : ℝ) • Q))
    have hT_sa : IsSelfAdjoint T := isSelfAdjoint_exp_of_isSelfAdjoint hQ_half_sa
    have hT_sq : T * T = NormedSpace.exp (-Q) := by
      dsimp only [T]
      rw [← NormedSpace.exp_add_of_commute (Commute.refl _), ← neg_add, ← two_smul ℝ, smul_smul]
      norm_num
    have hexp_le : ‖NormedSpace.exp (-Q)‖ ≤ c := by
      rw [exp_neg_polarLogOp]
      refine ContinuousLinearMap.opNorm_le_bound _ hc0.le fun u ↦ ?_
      refine (denseRange_decompEmbed hB L).induction ?_
        (isClosed_le (by fun_prop) (continuous_const.mul continuous_norm)) u
      rintro _ ⟨f, rfl⟩
      simp only [ContinuousLinearMap.comp_apply, symmExtCLM_decompEmbed, symmExtOther_decompEmbed,
        norm_decompEmbed]
      calc L.decompNorm (Ls.toSymm (L.toSymm f))
          ≤ c * L.decompNorm (L.toSymm f) := hc s hs (L.toSymm f)
        _ = c * L.decompNorm f := by rw [L.decompNorm_toSymm hB]
    have hT_le : ‖T‖ ≤ Real.sqrt c := by
      refine Real.le_sqrt_of_sq_le ?_
      calc ‖T‖ ^ 2 = ‖T‖ * ‖T‖ := sq ‖T‖
        _ = ‖star T * T‖ := (CStarRing.norm_star_mul_self (x := T)).symm
        _ = ‖T * T‖ := by rw [hT_sa.star_eq]
        _ = ‖NormedSpace.exp (-Q)‖ := by rw [hT_sq]
        _ ≤ c := hexp_le
    let E_pos : DecompExt hB L →L[ℂ] DecompExt hB L := NormedSpace.exp ((1 / 2 : ℝ) • Q)
    have hTE : T * E_pos = 1 := by
      dsimp only [T, E_pos]
      rw [← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl ((1 / 2 : ℝ) • Q))),
        neg_add_cancel, NormedSpace.exp_zero]
    let Us := (unitaryGroupExt hB L U hU0 hUadd hU hJt s : DecompExt hB L →L[ℂ] DecompExt hB L)
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg c) fun u ↦ ?_
    have hE_norm : ‖E_pos (Us u)‖ = ‖u‖ :=
      exp_half_polarLogOp_norm_apply hB L U hU0 hUadd hU hJt s hLM u
    calc ‖Us u‖ = ‖T (E_pos (Us u))‖ := by
          rw [← mul_apply_eq_comp, hTE, one_apply_eq_self]
      _ ≤ ‖T‖ * ‖E_pos (Us u)‖ := T.le_opNorm _
      _ ≤ Real.sqrt c * ‖u‖ := by
          rw [hE_norm]
          exact mul_le_mul_of_nonneg_right hT_le (norm_nonneg u)
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [← neg_neg t, norm_unitaryGroupExt_neg]
    exact hpos (-t) (neg_pos.mpr ht)
  · rw [unitaryGroupExt_zero]
    by_cases hsub : Subsingleton H
    · have hzero : (ContinuousLinearMap.id ℂ (DecompExt hB L)) = 0 := by
        ext u
        refine (denseRange_decompEmbed hB L).induction ?_
          (isClosed_eq continuous_id continuous_const) u
        rintro _ ⟨f, rfl⟩
        rw [ContinuousLinearMap.id_apply, zero_apply, Subsingleton.eq_zero f, map_zero]
      rw [hzero, norm_zero]
      exact Real.sqrt_nonneg c
    · obtain ⟨f, g, hfg⟩ := not_subsingleton_iff_nontrivial.mp hsub |>.exists_pair_ne
      have hne : f - g ≠ 0 := sub_ne_zero.mpr hfg
      have hnorm_pos : 0 < L.decompNorm (f - g) := by
        rw [← norm_decompEmbed hB L]
        refine norm_pos_iff.mpr fun h0 ↦ hne ?_
        have hinner0 : L.decompInner (f - g) (f - g) = 0 := by
          rw [← inner_decompEmbed hB L, h0, inner_zero_left]
        exact L.decompInner_definite hB hinner0
      let L1 := evolvedDecomp L U hU 1
      have hsq_le : L.decompNorm (f - g) ≤ c ^ 2 * L.decompNorm (f - g) := by
        calc L.decompNorm (f - g)
            = L.decompNorm (L1.toSymm (L1.toSymm (f - g))) := by rw [L1.toSymm_involutive]
          _ ≤ c * L.decompNorm (L1.toSymm (f - g)) := hc 1 zero_lt_one _
          _ ≤ c * (c * L.decompNorm (f - g)) :=
              mul_le_mul_of_nonneg_left (hc 1 zero_lt_one _) hc0.le
          _ = c ^ 2 * L.decompNorm (f - g) := by ring
      have hc2 : 1 ≤ c ^ 2 := by nlinarith
      have hc1 : 1 ≤ c := by nlinarith [sq_nonneg (c - 1)]
      exact (ContinuousLinearMap.norm_id_le).trans (Real.le_sqrt_of_sq_le (by nlinarith))
  · exact hpos t ht

end PropositionUf50

end Papers.arxiv_2411_04247
