module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. T. Gowers, Ben Green, Freddie Manners,
   Terence Tao, "Marton's Conjecture in abelian groups with bounded torsion", arXiv:2404.02244,
   https://arxiv.org/abs/2404.02244v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02244.Entropy.Defs
public import Papers.arxiv_2404_02244.Entropy.RuzsaCalculus
public import Papers.arxiv_2404_02244.Entropy.RuzsaBounds
public import Papers.arxiv_2404_02244.Multidistance.Basic

/-!
# Chain Rules for Multidistance

Formalization of the chain rule for multidistance and its conditional, iterated, and matrix-sum
consequences from `arXiv:2404.02244` (Section 3):
- `Papers.arxiv_2404_02244.multidist_chain_rule`: unconditional chain rule for multidistance
  under an abelian group homomorphism (`\label{multidist-chain-rule}`, `\eqref{chain-eq}`).
- `Papers.arxiv_2404_02244.multidist_chain_rule_cond`: conditional chain rule for multidistance
  (`\label{multidist-chain-rule-cond}`, `\eqref{chain-eq-cond}`).
- `Papers.arxiv_2404_02244.iterHom`, `Papers.arxiv_2404_02244.multidist_chain_rule_iter`,
  `Papers.arxiv_2404_02244.multidist_chain_rule_iter_ge`: iterated multidistance chain rule
  along a tower of homomorphisms (`\label{multidist-chain-rule-iter}`, `\eqref{chain-eq-cond'}`,
  `\eqref{chain-eq-cond''}`).
- `Papers.arxiv_2404_02244.cor_multid`: row-sum vs. column-sum conditional mutual information
  bound.

## Source correspondence
- `main.tex`: `\label{multidist-chain-rule}`, `\label{cor-multid}`.

## Formalization Notes
None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2404_02244

section ChainRuleHelpers

private lemma entropyRV_apply {Ω α : Type*} (P : PMF Ω) (X : Ω → α) :
    entropyRV P X = entropyPMF (P.map X) := rfl

private lemma condEntropyRV_apply {Ω α β : Type*} (P : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    condEntropyRV P X Y = entropyRV P (fun ω ↦ (X ω, Y ω)) - entropyRV P Y := rfl

private lemma condMutualInfoRV_apply {Ω α β γ : Type*} (P : PMF Ω) (X : Ω → α) (Y : Ω → β)
    (Z : Ω → γ) :
    condMutualInfoRV P X Y Z =
      condEntropyRV P X Z + condEntropyRV P Y Z - condEntropyRV P (fun ω ↦ (X ω, Y ω)) Z := rfl

private lemma AreJointlyIndepRV.comp_of_isFinSupp {Ω ι β γ : Type*} [Fintype ι]
    {P : PMF Ω} (hP : IsFinSupp P) {X : ι → Ω → β} (h : AreJointlyIndepRV P X)
    (φ : ι → β → γ) : AreJointlyIndepRV P (fun i ω ↦ φ i (X i ω)) := by
  classical
  intro g
  let hp : ∀ i, IsFinSupp (P.map (X i)) := fun i ↦ hP.map (X i)
  have hlaw : (P.map fun ω i ↦ X i ω) = prodFinsetPMF hp := by
    refine PMF.ext fun f ↦ ?_
    rw [h f, prodFinsetPMF_apply]
  have hcomp : (P.map fun ω i ↦ φ i (X i ω)) =
      (prodFinsetPMF hp).map (fun f i ↦ φ i (f i)) := by
    rw [← hlaw, PMF.map_comp]; rfl
  rw [hcomp, prodFinsetPMF_map_coord hp φ, prodFinsetPMF_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [PMF.map_comp]; rfl

private lemma condEntropyRV_comp_left_of_injective {Ω α β γ : Type*} {P : PMF Ω}
    (hP : IsFinSupp P) (X : Ω → α) (Y : Ω → β) {g : α → γ} (hg : Function.Injective g) :
    condEntropyRV P (fun ω ↦ g (X ω)) Y = condEntropyRV P X Y := by
  rw [condEntropyRV_apply, condEntropyRV_apply]
  have h1 : entropyRV P (fun ω ↦ (g (X ω), Y ω)) = entropyRV P (fun ω ↦ (X ω, Y ω)) := by
    rw [show (fun ω ↦ (g (X ω), Y ω)) = (Prod.map g id) ∘ (fun ω ↦ (X ω, Y ω)) from rfl]
    exact entropyRV_comp_of_injOn P hP (hg.prodMap Function.injective_id).injOn
  rw [h1]

private lemma condEntropyRV_comp_right_of_injective {Ω α β γ : Type*} {P : PMF Ω}
    (hP : IsFinSupp P) (X : Ω → α) (Y : Ω → β) {g : β → γ} (hg : Function.Injective g) :
    condEntropyRV P X (fun ω ↦ g (Y ω)) = condEntropyRV P X Y := by
  rw [condEntropyRV_apply, condEntropyRV_apply]
  have h1 : entropyRV P (fun ω ↦ (X ω, g (Y ω))) = entropyRV P (fun ω ↦ (X ω, Y ω)) := by
    rw [show (fun ω ↦ (X ω, g (Y ω))) = (Prod.map id g) ∘ (fun ω ↦ (X ω, Y ω)) from rfl]
    exact entropyRV_comp_of_injOn P hP (Function.injective_id.prodMap hg).injOn
  have h2 : entropyRV P (fun ω ↦ g (Y ω)) = entropyRV P Y := by
    rw [show (fun ω ↦ g (Y ω)) = g ∘ Y from rfl]
    exact entropyRV_comp_of_injOn P hP hg.injOn
  rw [h1, h2]

private lemma condMutualInfoRV_comp_of_injective {Ω α α' β β' γ γ' : Type*} {P : PMF Ω}
    (hP : IsFinSupp P) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    {f : α → α'} (hf : Function.Injective f)
    {g : β → β'} (hg : Function.Injective g)
    {h : γ → γ'} (hh : Function.Injective h) :
    condMutualInfoRV P (fun ω ↦ f (X ω)) (fun ω ↦ g (Y ω)) (fun ω ↦ h (Z ω)) =
      condMutualInfoRV P X Y Z := by
  rw [condMutualInfoRV_eq_joint, condMutualInfoRV_eq_joint]
  have h1 : entropyRV P (fun ω ↦ (f (X ω), h (Z ω))) = entropyRV P (fun ω ↦ (X ω, Z ω)) := by
    rw [show (fun ω ↦ (f (X ω), h (Z ω))) = (Prod.map f h) ∘ (fun ω ↦ (X ω, Z ω)) from rfl]
    exact entropyRV_comp_of_injOn P hP (hf.prodMap hh).injOn
  have h2 : entropyRV P (fun ω ↦ (g (Y ω), h (Z ω))) = entropyRV P (fun ω ↦ (Y ω, Z ω)) := by
    rw [show (fun ω ↦ (g (Y ω), h (Z ω))) = (Prod.map g h) ∘ (fun ω ↦ (Y ω, Z ω)) from rfl]
    exact entropyRV_comp_of_injOn P hP (hg.prodMap hh).injOn
  have h3 : entropyRV P (fun ω ↦ ((f (X ω), g (Y ω)), h (Z ω))) =
      entropyRV P (fun ω ↦ ((X ω, Y ω), Z ω)) := by
    rw [show (fun ω ↦ ((f (X ω), g (Y ω)), h (Z ω))) =
      (Prod.map (Prod.map f g) h) ∘ (fun ω ↦ ((X ω, Y ω), Z ω)) from rfl]
    exact entropyRV_comp_of_injOn P hP ((hf.prodMap hg).prodMap hh).injOn
  have h4 : entropyRV P (fun ω ↦ h (Z ω)) = entropyRV P Z := by
    rw [show (fun ω ↦ h (Z ω)) = h ∘ Z from rfl]
    exact entropyRV_comp_of_injOn P hP hh.injOn
  rw [h1, h2, h3, h4]

private lemma condMultidistRV_comp_right_of_injective {Ω G α β ι : Type*} [AddCommGroup G]
    [Fintype ι] [DecidableEq ι] {P : PMF Ω} (hP : IsFinSupp P) (X : ι → Ω → G)
    (Y : ι → Ω → α) {g : α → β} (hg : Function.Injective g) :
    condMultidistRV P X (fun i ω ↦ g (Y i ω)) = condMultidistRV P X Y := by
  let hp : ∀ i, IsFinSupp (P.map fun ω ↦ (X i ω, Y i ω)) := fun i ↦ hP.map _
  let hp' : ∀ i, IsFinSupp (P.map fun ω ↦ (X i ω, g (Y i ω))) := fun i ↦ hP.map _
  let P_ind := prodFinsetPMF hp
  let P_ind' := prodFinsetPMF hp'
  have hP_ind : IsFinSupp P_ind := isFinSupp_prodFinsetPMF hp
  have hmap : P_ind.map (fun f i ↦ ((f i).1, g (f i).2)) = P_ind' := by
    have h1 := prodFinsetPMF_map_coord hp (fun _ (p : G × α) ↦ (p.1, g p.2))
    refine h1.trans ?_
    congr 1; funext i; rw [PMF.map_comp]; rfl
  have hce_sum : condEntropyRV P_ind' (fun f ↦ ∑ i, (f i).1) (fun f i ↦ (f i).2) =
      condEntropyRV P_ind (fun f ↦ ∑ i, (f i).1) (fun f i ↦ (f i).2) := by
    have hlaw_eq : P_ind'.map (fun f ↦ (∑ i, (f i).1, fun i ↦ (f i).2)) =
        P_ind.map (fun f ↦ (∑ i, (f i).1, fun i ↦ g (f i).2)) := by
      rw [← hmap, PMF.map_comp]; rfl
    rw [condEntropyRV_eq_of_map_eq hlaw_eq]
    exact condEntropyRV_comp_right_of_injective hP_ind
      (fun f ↦ ∑ i, (f i).1) (fun f i ↦ (f i).2)
      (g := fun y : ι → α ↦ fun i ↦ g (y i))
      (fun y₁ y₂ h ↦ funext fun i ↦ hg (congrFun h i))
  have hce_i : ∀ i : ι, condEntropyRV P (X i) (fun ω ↦ g (Y i ω)) =
      condEntropyRV P (X i) (Y i) := fun i ↦
    condEntropyRV_comp_right_of_injective hP (X i) (Y i) hg
  rw [condMultidistRV_eq hp', condMultidistRV_eq hp, hce_sum]
  congr 1; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ hce_i i

private lemma condMultidistRV_comp_left_addHom_of_injective {Ω G H α ι : Type*}
    [AddCommGroup G] [AddCommGroup H] [AddCommGroup α] [Fintype ι] [DecidableEq ι]
    {P : PMF Ω} (hP : IsFinSupp P) (X : ι → Ω → G) (Y : ι → Ω → α)
    (ψ : G × α →+ H) (hψ : ∀ y : α, Function.Injective (fun x : G ↦ ψ (x, y))) :
    condMultidistRV P (fun i ω ↦ ψ (X i ω, Y i ω)) Y = condMultidistRV P X Y := by
  let hp : ∀ i, IsFinSupp (P.map fun ω ↦ (X i ω, Y i ω)) := fun i ↦ hP.map _
  let hp' : ∀ i, IsFinSupp (P.map fun ω ↦ (ψ (X i ω, Y i ω), Y i ω)) := fun i ↦ hP.map _
  let P_ind := prodFinsetPMF hp
  let P_ind' := prodFinsetPMF hp'
  have hP_ind : IsFinSupp P_ind := isFinSupp_prodFinsetPMF hp
  have hmap : P_ind.map (fun f i ↦ (ψ (f i), (f i).2)) = P_ind' := by
    have h1 := prodFinsetPMF_map_coord hp (fun _ (p : G × α) ↦ (ψ p, p.2))
    refine h1.trans ?_
    congr 1; funext i; rw [PMF.map_comp]; rfl
  have hce_sum : condEntropyRV P_ind' (fun f ↦ ∑ i, (f i).1) (fun f i ↦ (f i).2) =
      condEntropyRV P_ind (fun f ↦ ∑ i, (f i).1) (fun f i ↦ (f i).2) := by
    have hlaw_eq : P_ind'.map (fun f ↦ (∑ i, (f i).1, fun i ↦ (f i).2)) =
        P_ind.map (fun f ↦ (∑ i, ψ (f i), fun i ↦ (f i).2)) := by
      rw [← hmap, PMF.map_comp]; rfl
    rw [condEntropyRV_eq_of_map_eq hlaw_eq, condEntropyRV_apply, condEntropyRV_apply]
    have hsum_hom : ∀ f : ι → G × α,
        (∑ i, ψ (f i), fun i ↦ (f i).2) =
          (fun p : G × (ι → α) ↦ (ψ (p.1, ∑ i, p.2 i), p.2))
            (∑ i, (f i).1, fun i ↦ (f i).2) := fun f ↦ by
      refine Prod.ext ?_ rfl
      dsimp only
      rw [← map_sum ψ (fun i ↦ f i) Finset.univ]
      congr 1
      exact Prod.ext Prod.fst_sum Prod.snd_sum
    have hinj : Function.Injective (fun p : G × (ι → α) ↦ (ψ (p.1, ∑ i, p.2 i), p.2)) := by
      intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
      have h1 := (Prod.mk.inj h).1
      have hy : y₁ = y₂ := (Prod.mk.inj h).2
      subst hy
      exact Prod.ext (hψ (∑ i, y₁ i) h1) rfl
    have hent_xy : entropyRV P_ind (fun f ↦ (∑ i, ψ (f i), fun i ↦ (f i).2)) =
        entropyRV P_ind (fun f ↦ (∑ i, (f i).1, fun i ↦ (f i).2)) := by
      rw [show (fun f : ι → G × α ↦ (∑ i, ψ (f i), fun i ↦ (f i).2)) =
          (fun p : G × (ι → α) ↦ (ψ (p.1, ∑ i, p.2 i), p.2)) ∘
            (fun f : ι → G × α ↦ (∑ i, (f i).1, fun i ↦ (f i).2)) from funext hsum_hom]
      exact entropyRV_comp_of_injOn P_ind hP_ind hinj.injOn
    rw [hent_xy]
  have hce_i : ∀ i : ι, condEntropyRV P (fun ω ↦ ψ (X i ω, Y i ω)) (Y i) =
      condEntropyRV P (X i) (Y i) := fun i ↦ by
    rw [condEntropyRV_apply, condEntropyRV_apply]
    have hinj_i : Function.Injective (fun p : G × α ↦ (ψ p, p.2)) := by
      intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
      have hy : y₁ = y₂ := (Prod.mk.inj h).2
      subst hy
      exact Prod.ext (hψ y₁ (Prod.mk.inj h).1) rfl
    have h1 : entropyRV P (fun ω ↦ (ψ (X i ω, Y i ω), Y i ω)) =
        entropyRV P (fun ω ↦ (X i ω, Y i ω)) := by
      rw [show (fun ω ↦ (ψ (X i ω, Y i ω), Y i ω)) =
        (fun p : G × α ↦ (ψ p, p.2)) ∘ (fun ω ↦ (X i ω, Y i ω)) from rfl]
      exact entropyRV_comp_of_injOn P hP hinj_i.injOn
    rw [h1]
  rw [condMultidistRV_eq hp', condMultidistRV_eq hp, hce_sum]
  congr 1; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ hce_i i

end ChainRuleHelpers

section MultidistanceChainRule

variable {Ω G H ι : Type*} [AddCommGroup G] [AddCommGroup H]

/-- **Chain rule for multidistance** (`\label{multidist-chain-rule}`, `\eqref{chain-eq}`):
for any homomorphism $\pi \colon G \to H$ of abelian groups and any jointly independent tuple
$X_I = (X_i)_{i \in I}$ of $G$-valued random variables,
$$
  \mathrm{D}[X_I] = \mathrm{D}[X_I \mid \pi(X_I)] + \mathrm{D}[\pi(X_I)] +
    \mathbf{I}\!\left[\sum_{i \in I} X_i : \pi(X_I) \,\middle|\,
      \pi\!\left(\sum_{i \in I} X_i\right)\right].
$$ -/
theorem multidist_chain_rule [Fintype ι] [DecidableEq ι] (π : G →+ H)
    {P : PMF Ω} (hP : IsFinSupp P) {X : ι → Ω → G} (hInd : AreJointlyIndepRV P X) :
    multidistRV P X =
      condMultidistRV P X (fun i ω ↦ π (X i ω)) +
        multidistRV P (fun i ω ↦ π (X i ω)) +
        condMutualInfoRV P (fun ω ↦ ∑ i, X i ω) (fun ω i ↦ π (X i ω))
          (fun ω ↦ π (∑ i, X i ω)) := by
  have hInd_pair : AreJointlyIndepRV P (fun i ω ↦ (X i ω, π (X i ω))) :=
    hInd.comp_of_isFinSupp hP (fun _ x ↦ (x, π x))
  have hInd_pi : AreJointlyIndepRV P (fun i ω ↦ π (X i ω)) :=
    hInd.comp_of_isFinSupp hP (fun _ ↦ π)
  rw [multidistRV_eq_of_jointIndep hP hInd,
    condMultidistRV_eq_of_jointIndep hP hInd_pair,
    multidistRV_eq_of_jointIndep hP hInd_pi]
  let S : Ω → G := fun ω ↦ ∑ i, X i ω
  let piX : Ω → (ι → H) := fun ω i ↦ π (X i ω)
  let πS : Ω → H := fun ω ↦ π (∑ i, X i ω)
  have hsum_pi : (fun ω ↦ ∑ i, π (X i ω)) = πS := by
    funext ω; exact (map_sum π (fun i ↦ X i ω) Finset.univ).symm
  have hmi : condMutualInfoRV P S piX πS =
      entropyRV P S - condEntropyRV P S piX - entropyRV P πS := by
    rw [condMutualInfoRV_eq_joint P S piX πS, condEntropyRV_apply]
    have h1 : entropyRV P (fun ω ↦ (S ω, πS ω)) = entropyRV P S := by
      rw [show (fun ω ↦ (S ω, πS ω)) = (fun g ↦ (g, π g)) ∘ S from rfl]
      exact entropyRV_comp_of_injOn P hP fun _ _ _ _ h ↦ (Prod.mk.inj h).1
    have h2 : entropyRV P (fun ω ↦ (piX ω, πS ω)) = entropyRV P piX := by
      have hcomp : (fun ω ↦ (piX ω, πS ω)) = (fun v : ι → H ↦ (v, ∑ i, v i)) ∘ piX := by
        funext ω
        refine Prod.ext rfl ?_
        dsimp only [Function.comp_apply, piX, πS]
        exact map_sum π (fun i ↦ X i ω) Finset.univ
      rw [hcomp]
      exact entropyRV_comp_of_injOn P hP fun _ _ _ _ h ↦ (Prod.mk.inj h).1
    have h3 : entropyRV P (fun ω ↦ ((S ω, piX ω), πS ω)) =
        entropyRV P (fun ω ↦ (S ω, piX ω)) := by
      rw [show (fun ω ↦ ((S ω, piX ω), πS ω)) =
        (fun p : G × (ι → H) ↦ (p, π p.1)) ∘ (fun ω ↦ (S ω, piX ω)) from rfl]
      exact entropyRV_comp_of_injOn P hP fun _ _ _ _ h ↦ (Prod.mk.inj h).1
    rw [h1, h2, h3]
    ring
  have hce_i : ∀ i : ι, condEntropyRV P (X i) (fun ω ↦ π (X i ω)) =
      entropyRV P (X i) - entropyRV P (fun ω ↦ π (X i ω)) := fun i ↦ by
    rw [condEntropyRV_apply]
    have h1 : entropyRV P (fun ω ↦ (X i ω, π (X i ω))) = entropyRV P (X i) := by
      rw [show (fun ω ↦ (X i ω, π (X i ω))) = (fun g ↦ (g, π g)) ∘ (X i) from rfl]
      exact entropyRV_comp_of_injOn P hP fun _ _ _ _ h ↦ (Prod.mk.inj h).1
    rw [h1]
  rw [hsum_pi]
  change entropyRV P S - (1 / (Fintype.card ι : ℝ)) * ∑ i, entropyRV P (X i) =
    (condEntropyRV P S piX -
      (1 / (Fintype.card ι : ℝ)) * ∑ i, condEntropyRV P (X i) (fun ω ↦ π (X i ω))) +
    (entropyRV P πS - (1 / (Fintype.card ι : ℝ)) * ∑ i, entropyRV P (fun ω ↦ π (X i ω))) +
    condMutualInfoRV P S piX πS
  simp_rw [hce_i, Finset.sum_sub_distrib, hmi]
  ring

/-- **Conditional chain rule for multidistance**
(`\label{multidist-chain-rule-cond}`, `\eqref{chain-eq-cond}`):
for any homomorphism $\pi \colon G \to H$ of abelian groups and any tuple $(X_i, Y_i)_{i \in I}$
of jointly independent pairs,
$$
  \mathrm{D}[X_I \mid Y_I] = \mathrm{D}[X_I \mid \pi(X_I), Y_I] + \mathrm{D}[\pi(X_I) \mid Y_I] +
    \mathbf{I}\!\left[\sum_{i \in I} X_i : \pi(X_I) \,\middle|\,
      \pi\!\left(\sum_{i \in I} X_i\right), Y_I\right].
$$ -/
theorem multidist_chain_rule_cond {α : Type*} [Fintype ι] [DecidableEq ι] (π : G →+ H)
    {P : PMF Ω} (hP : IsFinSupp P) {X : ι → Ω → G} {Y : ι → Ω → α}
    (hInd : AreJointlyIndepRV P (fun i ω ↦ (X i ω, Y i ω))) :
    condMultidistRV P X Y =
      condMultidistRV P X (fun i ω ↦ (π (X i ω), Y i ω)) +
        condMultidistRV P (fun i ω ↦ π (X i ω)) Y +
        condMutualInfoRV P (fun ω ↦ ∑ i, X i ω) (fun ω i ↦ π (X i ω))
          (fun ω ↦ (π (∑ i, X i ω), fun i ↦ Y i ω)) := by
  have hInd1 : AreJointlyIndepRV P (fun i ω ↦ (X i ω, (π (X i ω), Y i ω))) :=
    hInd.comp_of_isFinSupp hP (fun _ p ↦ (p.1, (π p.1, p.2)))
  have hInd2 : AreJointlyIndepRV P (fun i ω ↦ (π (X i ω), Y i ω)) :=
    hInd.comp_of_isFinSupp hP (fun _ p ↦ (π p.1, p.2))
  rw [condMultidistRV_eq_of_jointIndep hP hInd,
    condMultidistRV_eq_of_jointIndep hP hInd1,
    condMultidistRV_eq_of_jointIndep hP hInd2]
  let S : Ω → G := fun ω ↦ ∑ i, X i ω
  let piX : Ω → (ι → H) := fun ω i ↦ π (X i ω)
  let πS : Ω → H := fun ω ↦ π (∑ i, X i ω)
  let Yall : Ω → (ι → α) := fun ω i ↦ Y i ω
  have hsum_pi : (fun ω ↦ ∑ i, π (X i ω)) = πS := by
    funext ω; exact (map_sum π (fun i ↦ X i ω) Finset.univ).symm
  have hmi : condMutualInfoRV P S piX (fun ω ↦ (πS ω, Yall ω)) =
      condEntropyRV P S Yall -
        condEntropyRV P S (fun ω i ↦ (π (X i ω), Y i ω)) -
        condEntropyRV P πS Yall := by
    rw [condMutualInfoRV_eq_joint P S piX (fun ω ↦ (πS ω, Yall ω))]
    have h1 : entropyRV P (fun ω ↦ (S ω, (πS ω, Yall ω))) =
        entropyRV P (fun ω ↦ (S ω, Yall ω)) := by
      rw [show (fun ω ↦ (S ω, (πS ω, Yall ω))) =
        (fun p : G × (ι → α) ↦ (p.1, (π p.1, p.2))) ∘ (fun ω ↦ (S ω, Yall ω)) from rfl]
      exact entropyRV_comp_of_injOn P hP fun _ _ _ _ h ↦
        Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).2
    have h2 : entropyRV P (fun ω ↦ (piX ω, (πS ω, Yall ω))) =
        entropyRV P (fun ω ↦ (piX ω, Yall ω)) := by
      have hcomp : (fun ω ↦ (piX ω, (πS ω, Yall ω))) =
          (fun p : (ι → H) × (ι → α) ↦ (p.1, (∑ i, p.1 i, p.2))) ∘
            (fun ω ↦ (piX ω, Yall ω)) := by
        funext ω
        refine Prod.ext rfl (Prod.ext ?_ rfl)
        dsimp only [Function.comp_apply, piX, πS]
        exact map_sum π (fun i ↦ X i ω) Finset.univ
      rw [hcomp]
      exact entropyRV_comp_of_injOn P hP fun _ _ _ _ h ↦
        Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).2
    have h3 : entropyRV P (fun ω ↦ ((S ω, piX ω), (πS ω, Yall ω))) =
        entropyRV P (fun ω ↦ (S ω, (piX ω, Yall ω))) := by
      rw [show (fun ω ↦ ((S ω, piX ω), (πS ω, Yall ω))) =
        (fun p : G × ((ι → H) × (ι → α)) ↦ ((p.1, p.2.1), (π p.1, p.2.2))) ∘
          (fun ω ↦ (S ω, (piX ω, Yall ω))) from rfl]
      exact entropyRV_comp_of_injOn P hP fun _ _ _ _ h ↦
        Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).1
          (Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).2
            (Prod.mk.inj (Prod.mk.inj h).2).2)
    have h4 : entropyRV P (fun ω ↦ (πS ω, Yall ω)) =
        condEntropyRV P πS Yall + entropyRV P Yall := by
      rw [condEntropyRV_apply]; ring
    have h5 : entropyRV P (fun ω ↦ (S ω, Yall ω)) =
        condEntropyRV P S Yall + entropyRV P Yall := by
      rw [condEntropyRV_apply]; ring
    have h6 : entropyRV P (fun ω ↦ (S ω, (piX ω, Yall ω))) -
        entropyRV P (fun ω ↦ (piX ω, Yall ω)) =
        condEntropyRV P S (fun ω i ↦ (π (X i ω), Y i ω)) := by
      rw [← condEntropyRV_apply]
      exact condEntropyRV_comp_right_of_injective hP S (fun ω i ↦ (π (X i ω), Y i ω))
        (g := fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2))
        (fun f₁ f₂ h ↦ funext fun i ↦
          Prod.ext (congrFun (Prod.mk.inj h).1 i) (congrFun (Prod.mk.inj h).2 i))
    rw [h1, h2, h3, h4, h5]
    linarith only [h6]
  have hce_i : ∀ i : ι,
      condEntropyRV P (X i) (fun ω ↦ (π (X i ω), Y i ω)) +
        condEntropyRV P (fun ω ↦ π (X i ω)) (Y i) =
      condEntropyRV P (X i) (Y i) := fun i ↦ by
    rw [← condEntropyRV_prod_left P hP]
    exact condEntropyRV_comp_left_of_injective hP (X i) (Y i)
      (g := fun x ↦ (x, π x)) (fun _ _ h ↦ (Prod.mk.inj h).1)
  rw [hsum_pi]
  change condEntropyRV P S Yall - (1 / (Fintype.card ι : ℝ)) * ∑ i, condEntropyRV P (X i) (Y i) =
    (condEntropyRV P S (fun ω i ↦ (π (X i ω), Y i ω)) -
      (1 / (Fintype.card ι : ℝ)) *
        ∑ i, condEntropyRV P (X i) (fun ω ↦ (π (X i ω), Y i ω))) +
    (condEntropyRV P πS Yall -
      (1 / (Fintype.card ι : ℝ)) * ∑ i, condEntropyRV P (fun ω ↦ π (X i ω)) (Y i)) +
    condMutualInfoRV P S piX (fun ω ↦ (πS ω, Yall ω))
  simp_rw [← hce_i, Finset.sum_add_distrib, hmi]
  ring

/-- Transport an `AddMonoidHom` along an equality of `Fin (m + 1)` indices. -/
def finHomCast {m : ℕ} {G : Fin (m + 1) → Type*} [∀ d, AddCommGroup (G d)]
    {a b : Fin (m + 1)} (h : a = b) : G a →+ G b := by
  subst h; exact AddMonoidHom.id (G a)

@[simp] lemma finHomCast_rfl {m : ℕ} {G : Fin (m + 1) → Type*} [∀ d, AddCommGroup (G d)]
    (a : Fin (m + 1)) : finHomCast (G := G) (rfl : a = a) = AddMonoidHom.id (G a) := rfl

lemma finHomCast_comp {m : ℕ} {G : Fin (m + 1) → Type*} [∀ d, AddCommGroup (G d)]
    {a b c : Fin (m + 1)} (h1 : a = b) (h2 : b = c) :
    (finHomCast (G := G) h2).comp (finHomCast (G := G) h1) =
      finHomCast (G := G) (h1.trans h2) := by
  subst h1; subst h2; rfl

lemma finHomCast_comp_apply {m : ℕ} {G : Fin (m + 1) → Type*} [∀ d, AddCommGroup (G d)]
    {a b c : Fin (m + 1)} (h1 : a = b) (h2 : b = c) (x : G a) :
    finHomCast (G := G) h2 (finHomCast (G := G) h1 x) =
      finHomCast (G := G) (h1.trans h2) x := by
  subst h1; subst h2; rfl

/-- Auxiliary right-indexed composition of transition homomorphisms along `Fin (m + 1)`. -/
def iterHomAux {m : ℕ} {G : Fin (m + 1) → Type*} [∀ d, AddCommGroup (G d)]
    (f : ∀ d : Fin m, G d.succ →+ G d.castSucc) :
    ∀ (k : ℕ) (hk : k ≤ m), G (Fin.last m) →+ G ⟨m - k, by omega⟩
  | 0, _ => finHomCast (Fin.ext (by simp))
  | k + 1, hk =>
    let d : Fin m := ⟨m - (k + 1), by omega⟩
    (f d).comp ((finHomCast (Fin.ext (by simp [d]; omega))).comp (iterHomAux f k (by omega)))

/-- Composite homomorphism $\pi_d \colon G_m \to G_d$ obtained from a chain of homomorphisms
$G_m \to G_{m-1} \to \dots \to G_1 \to G_0$. -/
def iterHom {m : ℕ} {G : Fin (m + 1) → Type*} [∀ d, AddCommGroup (G d)]
    (f : ∀ d : Fin m, G d.succ →+ G d.castSucc) (d : Fin (m + 1)) :
    G (Fin.last m) →+ G d :=
  (finHomCast (show (⟨m - (m - d.1), by omega⟩ : Fin (m + 1)) = d from
    Fin.ext (by have := d.2; simp only; omega))).comp
    (iterHomAux f (m - d.1) (by omega))

private lemma iterHomAux_succ {m : ℕ} {G : Fin (m + 1) → Type*} [∀ d, AddCommGroup (G d)]
    (f : ∀ d : Fin m, G d.succ →+ G d.castSucc) (k : ℕ) (hk : k + 1 ≤ m) :
    iterHomAux f (k + 1) hk =
      (f ⟨m - (k + 1), by omega⟩).comp
        ((finHomCast (Fin.ext (by simp; omega))).comp (iterHomAux f k (by omega))) := rfl

private lemma iterHomAux_congr {m : ℕ} {G : Fin (m + 1) → Type*} [∀ d, AddCommGroup (G d)]
    (f : ∀ d : Fin m, G d.succ →+ G d.castSucc) {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ m) (hk₂ : k₂ ≤ m)
    (h : k₁ = k₂) (x : G (Fin.last m)) :
    finHomCast (Fin.ext (by omega : m - k₁ = m - k₂)) (iterHomAux f k₁ hk₁ x) =
      iterHomAux f k₂ hk₂ x := by
  subst h; rfl

@[simp] lemma iterHom_last {m : ℕ} {G : Fin (m + 1) → Type*} [∀ d, AddCommGroup (G d)]
    (f : ∀ d : Fin m, G d.succ →+ G d.castSucc) :
    iterHom f (Fin.last m) = AddMonoidHom.id (G (Fin.last m)) := by
  ext x
  have h1 := iterHomAux_congr f (by omega : m - (Fin.last m).1 ≤ m) (Nat.zero_le m)
    (by simp) x
  have h1' : iterHomAux f (m - (Fin.last m).1) (by omega) x =
      finHomCast (Fin.ext (by simp only [Fin.val_last, Nat.sub_self, Nat.sub_zero]))
        (iterHomAux f 0 (Nat.zero_le m) x) := by
    rw [← h1, ← AddMonoidHom.comp_apply, finHomCast_comp (G := G), finHomCast_rfl,
      AddMonoidHom.id_apply]
  change (finHomCast _) (iterHomAux f (m - (Fin.last m).1) _ x) = x
  rw [h1', ← AddMonoidHom.comp_apply, finHomCast_comp (G := G)]
  have h0 : iterHomAux f 0 (Nat.zero_le m) x = finHomCast (Fin.ext (by simp)) x := rfl
  rw [h0, ← AddMonoidHom.comp_apply, finHomCast_comp (G := G), finHomCast_rfl,
    AddMonoidHom.id_apply]

lemma iterHom_castSucc {m : ℕ} {G : Fin (m + 1) → Type*} [∀ d, AddCommGroup (G d)]
    (f : ∀ d : Fin m, G d.succ →+ G d.castSucc) (d : Fin m) :
    iterHom f d.castSucc = (f d).comp (iterHom f d.succ) := by
  ext x
  simp only [iterHom, AddMonoidHom.comp_apply]
  have hstep : m - d.castSucc.1 = (m - d.succ.1) + 1 := by
    simp only [Fin.val_castSucc, Fin.val_succ]; have := d.2; omega
  have h1 := iterHomAux_congr f (by omega : m - d.castSucc.1 ≤ m)
    (by omega : (m - d.succ.1) + 1 ≤ m) hstep x
  have h1' : iterHomAux f (m - d.castSucc.1) (by omega) x =
      finHomCast (Fin.ext (by simp only [Fin.val_castSucc, Fin.val_succ]; have := d.2; omega))
        (iterHomAux f ((m - d.succ.1) + 1) (by omega) x) := by
    rw [← h1, ← AddMonoidHom.comp_apply, finHomCast_comp (G := G), finHomCast_rfl,
      AddMonoidHom.id_apply]
  rw [h1', iterHomAux_succ, ← AddMonoidHom.comp_apply, finHomCast_comp (G := G)]
  have hd_eq : (⟨m - ((m - d.succ.1) + 1), by omega⟩ : Fin m) = d :=
    Fin.ext (by simp only [Fin.val_succ]; have := d.2; omega)
  have hf_congr : ∀ {d₁ d₂ : Fin m} (hd : d₁ = d₂) (y : G d₁.succ),
      finHomCast (G := G) (congrArg Fin.castSucc hd) (f d₁ y) =
        f d₂ (finHomCast (G := G) (congrArg Fin.succ hd) y) := by
    intro d₁ d₂ hd y; subst hd; rfl
  rw [AddMonoidHom.comp_apply, hf_congr hd_eq]
  refine congrArg (f d) ?_
  dsimp only [AddMonoidHom.comp_apply]
  rw [finHomCast_comp_apply (G := G)]

lemma iterHom_congr {m : ℕ} {G : Fin (m + 1) → Type*} [∀ d, AddCommGroup (G d)]
    (f : ∀ d : Fin m, G d.succ →+ G d.castSucc) {a b : Fin (m + 1)} (h : a = b)
    (x : G (Fin.last m)) :
    iterHom f a x = finHomCast h.symm (iterHom f b x) := by
  subst h; rfl

attribute [local irreducible] finHomCast iterHomAux iterHom

/-- **Iterated chain rule for multidistance**
(`\label{multidist-chain-rule-iter}`, `\eqref{chain-eq-cond'}`):
for a chain $G_m \to G_{m-1} \to \dots \to G_1 \to G_0 = \{0\}$ of homomorphisms of abelian
groups and jointly independent $G_m$-valued random variables $X_I = (X_i)_{i \in I}$,
$$
  \mathrm{D}[X_I] = \sum_{d=1}^m \mathrm{D}[\pi_d(X_I) \mid \pi_{d-1}(X_I)] +
    \sum_{d=1}^{m-1} \mathbf{I}\!\left[\sum_{i \in I} X_i : \pi_d(X_I) \,\middle|\,
      \pi_d\!\left(\sum_{i \in I} X_i\right), \pi_{d-1}(X_I)\right].
$$ -/
theorem multidist_chain_rule_iter {Ω : Type*} {m : ℕ} (hm : 1 ≤ m)
    {G : Fin (m + 1) → Type*} [∀ d, AddCommGroup (G d)] [Subsingleton (G 0)]
    (f : ∀ d : Fin m, G d.succ →+ G d.castSucc)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : PMF Ω} (hP : IsFinSupp P) {X : ι → Ω → G (Fin.last m)}
    (hInd : AreJointlyIndepRV P X) :
    multidistRV P X =
      (∑ d : Fin m, condMultidistRV P (fun i ω ↦ iterHom f d.succ (X i ω))
        (fun i ω ↦ iterHom f d.castSucc (X i ω))) +
      (∑ d ∈ Finset.univ.filter (fun d : Fin m ↦ 1 ≤ d.1),
        condMutualInfoRV P (fun ω ↦ ∑ i, X i ω)
          (fun ω i ↦ iterHom f d.castSucc (X i ω))
          (fun ω ↦ (iterHom f d.castSucc (∑ i, X i ω),
            fun i ↦ iterHom f ⟨d.1 - 1, by omega⟩ (X i ω)))) := by
  have hind_k : ∀ (k : ℕ) (hkm : k < m),
      multidistRV P X =
        (∑ d ∈ Finset.univ.filter (fun d : Fin m ↦ d.1 < k),
          condMultidistRV P (fun i ω ↦ iterHom f d.succ (X i ω))
            (fun i ω ↦ iterHom f d.castSucc (X i ω))) +
        (∑ d ∈ Finset.univ.filter (fun d : Fin m ↦ 1 ≤ d.1 ∧ d.1 ≤ k),
          condMutualInfoRV P (fun ω ↦ ∑ i, X i ω)
            (fun ω i ↦ iterHom f d.castSucc (X i ω))
            (fun ω ↦ (iterHom f d.castSucc (∑ i, X i ω),
              fun i ↦ iterHom f ⟨d.1 - 1, by omega⟩ (X i ω)))) +
        condMultidistRV P X (fun i ω ↦ iterHom f ⟨k, by omega⟩ (X i ω)) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hflt1 : Finset.univ.filter (fun d : Fin m ↦ d.1 < 0) = ∅ := by
        ext d; simp
      have hflt2 : Finset.univ.filter (fun d : Fin m ↦ 1 ≤ d.1 ∧ d.1 ≤ 0) = ∅ := by
        ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; omega
      have h0 : (⟨0, by omega⟩ : Fin (m + 1)) = (0 : Fin (m + 1)) := Fin.ext rfl
      rw [hflt1, hflt2, Finset.sum_empty, Finset.sum_empty, zero_add, zero_add, h0,
        condMultidistRV_of_subsingleton]
    | succ k ih =>
      intro hkm
      have ih_k := ih (by omega)
      let dk : Fin m := ⟨k, by omega⟩
      let dk_next : Fin m := ⟨k + 1, hkm⟩
      have hflt1 : Finset.univ.filter (fun d : Fin m ↦ d.1 < k + 1) =
          insert dk (Finset.univ.filter (fun d : Fin m ↦ d.1 < k)) := by
        ext d; simp only [dk, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      have hnot1 : dk ∉ Finset.univ.filter (fun d : Fin m ↦ d.1 < k) := by
        simp only [dk, Finset.mem_filter, Finset.mem_univ, true_and, lt_self_iff_false,
          not_false_eq_true]
      have hflt2 : Finset.univ.filter (fun d : Fin m ↦ 1 ≤ d.1 ∧ d.1 ≤ k + 1) =
          insert dk_next (Finset.univ.filter (fun d : Fin m ↦ 1 ≤ d.1 ∧ d.1 ≤ k)) := by
        ext d; simp only [dk_next, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      have hnot2 : dk_next ∉ Finset.univ.filter (fun d : Fin m ↦ 1 ≤ d.1 ∧ d.1 ≤ k) := by
        simp only [dk_next, Finset.mem_filter, Finset.mem_univ, true_and, not_and]; omega
      rw [hflt1, hflt2, Finset.sum_insert hnot1, Finset.sum_insert hnot2]
      have hInd_pair : AreJointlyIndepRV P
          (fun i ω ↦ (X i ω, iterHom f dk.castSucc (X i ω))) :=
        hInd.comp_of_isFinSupp hP (fun _ x ↦ (x, iterHom f dk.castSucc x))
      have hcr := multidist_chain_rule_cond (iterHom f dk.succ) hP hInd_pair
      have hdrop : condMultidistRV P X
          (fun i ω ↦ (iterHom f dk.succ (X i ω), iterHom f dk.castSucc (X i ω))) =
          condMultidistRV P X (fun i ω ↦ iterHom f dk.succ (X i ω)) := by
        have hfun : (fun i ω ↦ (iterHom f dk.succ (X i ω), iterHom f dk.castSucc (X i ω))) =
            (fun i ω ↦ (fun h : G dk.succ ↦ (h, f dk h)) (iterHom f dk.succ (X i ω))) := by
          funext i ω; refine Prod.ext rfl ?_
          rw [iterHom_castSucc, AddMonoidHom.comp_apply]
        rw [hfun]
        exact condMultidistRV_comp_right_of_injective hP X
          (fun i ω ↦ iterHom f dk.succ (X i ω))
          (g := fun h : G dk.succ ↦ (h, f dk h))
          (fun _ _ h ↦ (Prod.mk.inj h).1)
      rw [hdrop] at hcr
      have hmi_eq :
          condMutualInfoRV P (fun ω ↦ ∑ i, X i ω)
            (fun ω i ↦ iterHom f dk_next.castSucc (X i ω))
            (fun ω ↦ (iterHom f dk_next.castSucc (∑ i, X i ω),
              fun i ↦ iterHom f ⟨dk_next.1 - 1, by omega⟩ (X i ω))) =
          condMutualInfoRV P (fun ω ↦ ∑ i, X i ω)
            (fun ω i ↦ iterHom f dk.succ (X i ω))
            (fun ω ↦ (iterHom f dk.succ (∑ i, X i ω),
              fun i ↦ iterHom f dk.castSucc (X i ω))) := rfl
      rw [hmi_eq]
      have hrem1 : condMultidistRV P X (fun i ω ↦ iterHom f dk.castSucc (X i ω)) =
          condMultidistRV P X (fun i ω ↦ iterHom f ⟨k, by omega⟩ (X i ω)) := rfl
      have hrem2 : condMultidistRV P X (fun i ω ↦ iterHom f dk.succ (X i ω)) =
          condMultidistRV P X (fun i ω ↦ iterHom f ⟨k + 1, by omega⟩ (X i ω)) := rfl
      rw [hrem1] at hcr
      rw [← hrem2]
      linarith only [ih_k, hcr]
  have hm_eq := hind_k (m - 1) (by omega)
  let dlast : Fin m := ⟨m - 1, by omega⟩
  have huniv : (Finset.univ : Finset (Fin m)) =
      insert dlast (Finset.univ.filter (fun d : Fin m ↦ d.1 < m - 1)) := by
    ext d; simp only [dlast, Finset.mem_univ, true_iff, true_and, Finset.mem_insert,
      Finset.mem_filter, Fin.ext_iff]
    exact (Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt d.2)).symm
  have hnot_last : dlast ∉ Finset.univ.filter (fun d : Fin m ↦ d.1 < m - 1) := by
    simp only [dlast, Finset.mem_filter, Finset.mem_univ, true_and, lt_self_iff_false,
      not_false_eq_true]
  have hall2 : Finset.univ.filter (fun d : Fin m ↦ 1 ≤ d.1 ∧ d.1 ≤ m - 1) =
      Finset.univ.filter (fun d : Fin m ↦ 1 ≤ d.1) := by
    ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Nat.le_sub_one_of_lt d.2⟩⟩
  have hlast_succ : dlast.succ = Fin.last m := Fin.ext (by simp [dlast]; omega)
  have hrem_last :
      condMultidistRV P X (fun i ω ↦ iterHom f ⟨m - 1, by omega⟩ (X i ω)) =
      condMultidistRV P (fun i ω ↦ iterHom f dlast.succ (X i ω))
        (fun i ω ↦ iterHom f dlast.castSucc (X i ω)) := by
    let ψ : G (Fin.last m) × G dlast.castSucc →+ G dlast.succ :=
      (finHomCast (G := G) hlast_succ.symm).comp
        (AddMonoidHom.fst (G (Fin.last m)) (G dlast.castSucc))
    have hfun : (fun i ω ↦ iterHom f dlast.succ (X i ω)) =
        (fun i ω ↦ ψ (X i ω, iterHom f dlast.castSucc (X i ω))) := by
      funext i ω
      dsimp only [ψ, AddMonoidHom.comp_apply]
      rw [iterHom_congr f hlast_succ, iterHom_last, AddMonoidHom.id_apply]
      rfl
    rw [hfun]
    symm
    exact condMultidistRV_comp_left_addHom_of_injective hP X _ ψ
      (fun y x₁ x₂ h ↦ by
        dsimp only [ψ, AddMonoidHom.comp_apply] at h
        have hback := congrArg (finHomCast (G := G) hlast_succ) h
        rw [finHomCast_comp_apply (G := G), finHomCast_comp_apply (G := G),
          finHomCast_rfl] at hback
        exact hback)
  have hsum1 :
      (∑ d : Fin m, condMultidistRV P (fun i ω ↦ iterHom f d.succ (X i ω))
        (fun i ω ↦ iterHom f d.castSucc (X i ω))) =
      condMultidistRV P (fun i ω ↦ iterHom f dlast.succ (X i ω))
        (fun i ω ↦ iterHom f dlast.castSucc (X i ω)) +
      ∑ d ∈ Finset.univ.filter (fun d : Fin m ↦ d.1 < m - 1),
        condMultidistRV P (fun i ω ↦ iterHom f d.succ (X i ω))
          (fun i ω ↦ iterHom f d.castSucc (X i ω)) := by
    conv_lhs => rw [huniv, Finset.sum_insert hnot_last]
  rw [hall2, hrem_last] at hm_eq
  rw [hsum1]
  linarith only [hm_eq]

/-- Inequality form of the iterated multidistance chain rule
(`\label{multidist-chain-rule-iter}`, `\eqref{chain-eq-cond''}`):
retaining only the $d = 1$ mutual information term and discarding the remaining nonnegative
conditional mutual information terms gives
$$
  \mathrm{D}[X_I] \ge \sum_{d=1}^m \mathrm{D}[\pi_d(X_I) \mid \pi_{d-1}(X_I)] +
    \mathbf{I}\!\left[\sum_{i \in I} X_i : \pi_1(X_I) \,\middle|\,
      \pi_1\!\left(\sum_{i \in I} X_i\right)\right].
$$ -/
theorem multidist_chain_rule_iter_ge {Ω : Type*} {m : ℕ} (hm : 1 ≤ m)
    {G : Fin (m + 1) → Type*} [∀ d, AddCommGroup (G d)] [Subsingleton (G 0)]
    (f : ∀ d : Fin m, G d.succ →+ G d.castSucc)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : PMF Ω} (hP : IsFinSupp P) {X : ι → Ω → G (Fin.last m)}
    (hInd : AreJointlyIndepRV P X) :
    (∑ d : Fin m, condMultidistRV P (fun i ω ↦ iterHom f d.succ (X i ω))
        (fun i ω ↦ iterHom f d.castSucc (X i ω))) +
      condMutualInfoRV P (fun ω ↦ ∑ i, X i ω)
        (fun ω i ↦ iterHom f ⟨1, by omega⟩ (X i ω))
        (fun ω ↦ iterHom f ⟨1, by omega⟩ (∑ i, X i ω)) ≤
      multidistRV P X := by
  rw [multidist_chain_rule_iter hm f hP hInd]
  rcases eq_or_ne m 1 with rfl | hm1
  · have hemp : Finset.univ.filter (fun d : Fin 1 ↦ 1 ≤ d.1) = ∅ := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      have := d.2; omega
    rw [hemp, Finset.sum_empty, add_zero]
    have hmi0 : condMutualInfoRV P (fun ω ↦ ∑ i, X i ω)
        (fun ω i ↦ iterHom f ⟨1, by omega⟩ (X i ω))
        (fun ω ↦ iterHom f ⟨1, by omega⟩ (∑ i, X i ω)) = 0 := by
      have h1 : (⟨1, by omega⟩ : Fin 2) = Fin.last 1 := Fin.ext rfl
      rw [h1]
      simp only [iterHom_last, AddMonoidHom.id_apply]
      rw [condMutualInfoRV_eq_joint]
      have ha : entropyRV P (fun ω ↦ (∑ i, X i ω, ∑ i, X i ω)) =
          entropyRV P (fun ω ↦ ∑ i, X i ω) := by
        rw [show (fun ω ↦ (∑ i, X i ω, ∑ i, X i ω)) =
          (fun s ↦ (s, s)) ∘ (fun ω ↦ ∑ i, X i ω) from rfl]
        exact entropyRV_comp_of_injOn P hP fun _ _ _ _ h ↦ (Prod.mk.inj h).1
      have hb : entropyRV P (fun ω ↦ ((∑ i, X i ω, fun i ↦ X i ω), ∑ i, X i ω)) =
          entropyRV P (fun ω ↦ (fun i ↦ X i ω, ∑ i, X i ω)) := by
        rw [show (fun ω ↦ ((∑ i, X i ω, fun i ↦ X i ω), ∑ i, X i ω)) =
          (fun p : (ι → G (Fin.last 1)) × G (Fin.last 1) ↦ ((p.2, p.1), p.2)) ∘
            (fun ω ↦ (fun i ↦ X i ω, ∑ i, X i ω)) from rfl]
        exact entropyRV_comp_of_injOn P hP fun _ _ _ _ h ↦
          Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).2 (Prod.mk.inj h).2
      rw [ha, hb]
      ring
    linarith only [hmi0]
  · have hm2 : 2 ≤ m := by omega
    let d1 : Fin m := ⟨1, hm2⟩
    have hd1_mem : d1 ∈ Finset.univ.filter (fun d : Fin m ↦ 1 ≤ d.1) := by
      simp [d1]
    have hnonneg : 0 ≤ ∑ d ∈ (Finset.univ.filter (fun d : Fin m ↦ 1 ≤ d.1)).erase d1,
        condMutualInfoRV P (fun ω ↦ ∑ i, X i ω)
          (fun ω i ↦ iterHom f d.castSucc (X i ω))
          (fun ω ↦ (iterHom f d.castSucc (∑ i, X i ω),
            fun i ↦ iterHom f ⟨d.1 - 1, by omega⟩ (X i ω))) :=
      Finset.sum_nonneg fun d _ ↦ condMutualInfoRV_nonneg_of_isFinSupp hP _ _ _
    have hsplit := Finset.add_sum_erase
      (Finset.univ.filter (fun d : Fin m ↦ 1 ≤ d.1))
      (fun d : Fin m ↦ condMutualInfoRV P (fun ω ↦ ∑ i, X i ω)
        (fun ω i ↦ iterHom f d.castSucc (X i ω))
        (fun ω ↦ (iterHom f d.castSucc (∑ i, X i ω),
          fun i ↦ iterHom f ⟨d.1 - 1, by omega⟩ (X i ω)))) hd1_mem
    have hd1_eq : condMutualInfoRV P (fun ω ↦ ∑ i, X i ω)
        (fun ω i ↦ iterHom f d1.castSucc (X i ω))
        (fun ω ↦ (iterHom f d1.castSucc (∑ i, X i ω),
          fun i ↦ iterHom f ⟨d1.1 - 1, by omega⟩ (X i ω))) =
        condMutualInfoRV P (fun ω ↦ ∑ i, X i ω)
          (fun ω i ↦ iterHom f ⟨1, by omega⟩ (X i ω))
          (fun ω ↦ iterHom f ⟨1, by omega⟩ (∑ i, X i ω)) := by
      have hc1 : d1.castSucc = ⟨1, by omega⟩ := Fin.ext rfl
      have hc0 : (⟨d1.1 - 1, by omega⟩ : Fin (m + 1)) = 0 := Fin.ext rfl
      rw [hc1, hc0, condMutualInfoRV_eq_joint, condMutualInfoRV_eq_joint]
      let g1 := iterHom f ⟨1, by omega⟩
      let g0 := iterHom f 0
      let emb : G ⟨1, by omega⟩ → G ⟨1, by omega⟩ × (ι → G 0) :=
        fun z ↦ (z, fun _ ↦ 0)
      have hemb_inj : Function.Injective emb := fun _ _ h ↦ (Prod.mk.inj h).1
      have h0_eq : ∀ ω, (fun i : ι ↦ g0 (X i ω)) = fun _ ↦ (0 : G 0) := fun ω ↦
        funext fun i ↦ Subsingleton.elim _ _
      have h1 : entropyRV P (fun ω ↦ (∑ i, X i ω, (g1 (∑ i, X i ω), fun i ↦ g0 (X i ω)))) =
          entropyRV P (fun ω ↦ (∑ i, X i ω, g1 (∑ i, X i ω))) := by
        have hcomp : (fun ω ↦ (∑ i, X i ω, (g1 (∑ i, X i ω), fun i ↦ g0 (X i ω)))) =
            (Prod.map id emb) ∘ (fun ω ↦ (∑ i, X i ω, g1 (∑ i, X i ω))) := by
          funext ω; exact Prod.ext rfl (Prod.ext rfl (h0_eq ω))
        rw [hcomp]
        exact entropyRV_comp_of_injOn P hP (Function.injective_id.prodMap hemb_inj).injOn
      have h2 : entropyRV P (fun ω ↦
          ((fun i ↦ g1 (X i ω)), (g1 (∑ i, X i ω), fun i ↦ g0 (X i ω)))) =
          entropyRV P (fun ω ↦ ((fun i ↦ g1 (X i ω)), g1 (∑ i, X i ω))) := by
        have hcomp : (fun ω ↦ ((fun i ↦ g1 (X i ω)), (g1 (∑ i, X i ω), fun i ↦ g0 (X i ω)))) =
            (Prod.map id emb) ∘ (fun ω ↦ ((fun i ↦ g1 (X i ω)), g1 (∑ i, X i ω))) := by
          funext ω; exact Prod.ext rfl (Prod.ext rfl (h0_eq ω))
        rw [hcomp]
        exact entropyRV_comp_of_injOn P hP (Function.injective_id.prodMap hemb_inj).injOn
      have h3 : entropyRV P (fun ω ↦
          ((∑ i, X i ω, fun i ↦ g1 (X i ω)), (g1 (∑ i, X i ω), fun i ↦ g0 (X i ω)))) =
          entropyRV P (fun ω ↦ ((∑ i, X i ω, fun i ↦ g1 (X i ω)), g1 (∑ i, X i ω))) := by
        have hcomp : (fun ω ↦
            ((∑ i, X i ω, fun i ↦ g1 (X i ω)), (g1 (∑ i, X i ω), fun i ↦ g0 (X i ω)))) =
            (Prod.map id emb) ∘
              (fun ω ↦ ((∑ i, X i ω, fun i ↦ g1 (X i ω)), g1 (∑ i, X i ω))) := by
          funext ω; exact Prod.ext rfl (Prod.ext rfl (h0_eq ω))
        rw [hcomp]
        exact entropyRV_comp_of_injOn P hP (Function.injective_id.prodMap hemb_inj).injOn
      have h4 : entropyRV P (fun ω ↦ (g1 (∑ i, X i ω), fun i ↦ g0 (X i ω))) =
          entropyRV P (fun ω ↦ g1 (∑ i, X i ω)) := by
        have hcomp : (fun ω ↦ (g1 (∑ i, X i ω), fun i ↦ g0 (X i ω))) =
            emb ∘ (fun ω ↦ g1 (∑ i, X i ω)) := by
          funext ω; exact Prod.ext rfl (h0_eq ω)
        rw [hcomp]
        exact entropyRV_comp_of_injOn P hP hemb_inj.injOn
      rw [h1, h2, h3, h4]
    linarith only [hnonneg, hsplit, hd1_eq]

end MultidistanceChainRule

section MultidistanceCorollary

private lemma AreJointlyIndepRV.curry {Ω ι κ β : Type*} [Fintype ι] [Fintype κ]
    {P : PMF Ω} (hP : IsFinSupp P) {X : ι → κ → Ω → β}
    (hInd : AreJointlyIndepRV P (fun p : ι × κ ↦ X p.1 p.2)) :
    AreJointlyIndepRV P (fun i ω j ↦ X i j ω) := by
  classical
  let hp : ∀ p : ι × κ, IsFinSupp (P.map (X p.1 p.2)) := fun p ↦ hP.map _
  have hlaw : (P.map fun ω p ↦ X p.1 p.2 ω) = prodFinsetPMF hp := by
    refine PMF.ext fun f ↦ ?_
    rw [hInd f, prodFinsetPMF_apply]
  have hrow : ∀ i : ι, (P.map fun ω j ↦ X i j ω) = prodFinsetPMF (fun j : κ ↦ hp (i, j)) := by
    intro i
    let e_i : κ ≃ Finset.univ.image (fun j : κ ↦ (i, j)) :=
      { toFun := fun j ↦ ⟨(i, j), Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
        invFun := fun u ↦ u.1.2
        left_inv := fun _ ↦ rfl
        right_inv := fun u ↦ by
          rcases Finset.mem_image.mp u.2 with ⟨j, _, hj⟩
          have hj2 : j = u.1.2 := congrArg Prod.snd hj
          subst hj2
          exact Subtype.ext hj }
    have h1 := prodFinsetPMF_map_equiv_subset hp e_i
    have hcomp : (P.map fun ω j ↦ X i j ω) =
        (prodFinsetPMF hp).map (fun (f : ι × κ → β) (j : κ) ↦ f (e_i j).1) := by
      rw [← hlaw, PMF.map_comp]; rfl
    rw [hcomp]
    exact h1
  intro g
  have huncurry : (P.map fun ω i j ↦ X i j ω) g =
      (P.map fun ω p ↦ X p.1 p.2 ω) (Function.uncurry g) := by
    rw [PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun ω ↦ ?_
    have hiff : g = (fun i j ↦ X i j ω) ↔
        Function.uncurry g = (fun p : ι × κ ↦ X p.1 p.2 ω) :=
      ⟨fun h ↦ funext fun p ↦ congrFun (congrFun h p.1) p.2,
       fun h ↦ funext fun i ↦ funext fun j ↦ congrFun h (i, j)⟩
    split_ifs with h1' h2' h3'
    · rfl
    · exact absurd (hiff.mp h1') h2'
    · exact absurd (hiff.mpr h3') h1'
    · rfl
  rw [huncurry, hInd (Function.uncurry g), Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [hrow i, prodFinsetPMF_apply]
  rfl

private lemma entropyPMF_prodFinsetPMF {κ β : Type*} [Fintype κ] [DecidableEq κ]
    {p : κ → PMF β} (hp : ∀ j, IsFinSupp (p j)) :
    entropyPMF (prodFinsetPMF hp) = ∑ j : κ, entropyPMF (p j) := by
  have hs : ∀ s : Finset κ,
      entropyRV (prodFinsetPMF hp) (fun (f : κ → β) (j : s) ↦ f j.1) =
        ∑ j ∈ s, entropyPMF (p j) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      have hle := entropyPMF_le_log_card
        (p := (prodFinsetPMF hp).map (fun (f : κ → β) (j : (∅ : Finset κ)) ↦ f j.1))
        (s := {(fun j : (∅ : Finset κ) ↦ False.elim (Finset.notMem_empty j.1 j.2))})
        (fun g _ ↦ Finset.mem_singleton.mpr
          (funext fun j ↦ False.elim (Finset.notMem_empty j.1 j.2)))
      rw [Finset.card_singleton, Nat.cast_one, Real.log_one] at hle
      exact le_antisymm hle (entropyRV_nonneg _ _)
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have hind := prodFinsetPMF_indep_eval_finset hp ha id id
      have hprod := hind.entropyRV_prod (isFinSupp_prodFinsetPMF hp)
      dsimp only [id_eq] at hprod
      let e : β × (s → β) ≃ (↑(insert a s) → β) :=
        { toFun := fun ⟨x, g⟩ u ↦ if hu : u.1 = a then x else
            g ⟨u.1, (Finset.mem_insert.mp u.2).resolve_left hu⟩
          invFun := fun g ↦ (g ⟨a, Finset.mem_insert_self a s⟩,
            fun u ↦ g ⟨u.1, Finset.mem_insert_of_mem u.2⟩)
          left_inv := fun ⟨x, g⟩ ↦ Prod.ext (by simp)
            (funext fun u ↦ by
              have hne : u.1 ≠ a := fun h ↦ ha (h ▸ u.2)
              simp [hne])
          right_inv := fun g ↦ funext fun u ↦ by
            by_cases hu : u.1 = a
            · have hu_eq : u = ⟨a, Finset.mem_insert_self a s⟩ := Subtype.ext hu
              subst hu_eq; simp
            · simp [hu] }
      have heq : entropyRV (prodFinsetPMF hp) (fun (f : κ → β) (j : ↑(insert a s)) ↦ f j.1) =
          entropyRV (prodFinsetPMF hp) (fun f ↦ (f a, fun j : s ↦ f j.1)) := by
        have hcomp_eq : (fun (f : κ → β) (j : ↑(insert a s)) ↦ f j.1) =
            e ∘ (fun f ↦ (f a, fun j : s ↦ f j.1)) := by
          funext f u
          dsimp only [Function.comp_apply, e, Equiv.coe_fn_mk]
          by_cases hu : u.1 = a
          · simp [hu]
          · simp [hu]
        rw [hcomp_eq]
        exact entropyRV_comp_of_injOn _ (isFinSupp_prodFinsetPMF hp) e.injective.injOn
      have ha_ent : entropyRV (prodFinsetPMF hp) (fun f : κ → β ↦ f a) = entropyPMF (p a) := by
        rw [entropyRV_apply, prodFinsetPMF_map_eval hp a]
      rw [heq, hprod, ha_ent, ih]
  have hfull := hs Finset.univ
  have hequiv : (prodFinsetPMF hp).map (fun (f : κ → β) (j : (Finset.univ : Finset κ)) ↦ f j.1) =
      (prodFinsetPMF hp).map (fun g : κ → β ↦ fun j : (Finset.univ : Finset κ) ↦ g j.1) := rfl
  have hinj : Function.Injective (fun (g : κ → β) (j : (Finset.univ : Finset κ)) ↦ g j.1) :=
    fun g₁ g₂ h ↦ funext fun j ↦ congrFun h ⟨j, Finset.mem_univ j⟩
  have h1 : entropyRV (prodFinsetPMF hp) (fun (f : κ → β) (j : (Finset.univ : Finset κ)) ↦ f j.1) =
      entropyPMF (prodFinsetPMF hp) := by
    rw [entropyRV_apply, hequiv]
    exact entropyPMF_map_of_injOn (isFinSupp_prodFinsetPMF hp) hinj.injOn
  rw [h1] at hfull
  exact hfull

private lemma entropyRV_pi_eq_sum_of_jointIndep {Ω κ β : Type*} [Fintype κ]
    {P : PMF Ω} (hP : IsFinSupp P) {Y : κ → Ω → β} (hInd : AreJointlyIndepRV P Y) :
    entropyRV P (fun ω j ↦ Y j ω) = ∑ j : κ, entropyRV P (Y j) := by
  classical
  let hp : ∀ j, IsFinSupp (P.map (Y j)) := fun j ↦ hP.map (Y j)
  have hlaw : (P.map fun ω j ↦ Y j ω) = prodFinsetPMF hp := by
    refine PMF.ext fun f ↦ ?_
    rw [hInd f, prodFinsetPMF_apply]
  rw [entropyRV_apply, hlaw, entropyPMF_prodFinsetPMF hp]
  rfl

private lemma multidistRV_pi {Ω G ι κ : Type*} [AddCommGroup G] [Fintype ι] [DecidableEq ι]
    [Fintype κ] {P : PMF Ω} (hP : IsFinSupp P) {X : ι → κ → Ω → G}
    (hInd : AreJointlyIndepRV P (fun p : ι × κ ↦ X p.1 p.2)) :
    multidistRV P (fun i ω j ↦ X i j ω) = ∑ j : κ, multidistRV P (fun i ↦ X i j) := by
  classical
  have hInd_row : AreJointlyIndepRV P (fun i ω j ↦ X i j ω) := hInd.curry hP
  have hInd_col : AreJointlyIndepRV P (fun j ω i ↦ X i j ω) :=
    (hInd.reindex (Equiv.prodComm κ ι)).curry hP
  have hInd_each_row : ∀ i : ι, AreJointlyIndepRV P (fun j ω ↦ X i j ω) := fun i ↦ by
    have hre := hInd.reindex (Equiv.sumCompl (fun p : ι × κ ↦ p.1 = i))
    have hsum_eq :
        (fun u ↦ (fun p : ι × κ ↦ X p.1 p.2) (Equiv.sumCompl (fun p : ι × κ ↦ p.1 = i) u)) =
        Sum.elim (fun u : {p : ι × κ // p.1 = i} ↦ X u.1.1 u.1.2)
          (fun u : {p : ι × κ // ¬ p.1 = i} ↦ X u.1.1 u.1.2) := by
      funext u; cases u <;> rfl
    rw [hsum_eq] at hre
    exact (areJointlyIndepRV_sum_elim_decomp hre).1.reindex
      { toFun := fun j ↦ ⟨(i, j), rfl⟩
        invFun := fun u ↦ u.1.2
        left_inv := fun _ ↦ rfl
        right_inv := fun u ↦ Subtype.ext (Prod.ext (Eq.symm u.2) rfl) }
  have hInd_each_col : ∀ j : κ, AreJointlyIndepRV P (fun i ω ↦ X i j ω) := fun j ↦ by
    have hre := hInd.reindex (Equiv.sumCompl (fun p : ι × κ ↦ p.2 = j))
    have hsum_eq :
        (fun u ↦ (fun p : ι × κ ↦ X p.1 p.2) (Equiv.sumCompl (fun p : ι × κ ↦ p.2 = j) u)) =
        Sum.elim (fun u : {p : ι × κ // p.2 = j} ↦ X u.1.1 u.1.2)
          (fun u : {p : ι × κ // ¬ p.2 = j} ↦ X u.1.1 u.1.2) := by
      funext u; cases u <;> rfl
    rw [hsum_eq] at hre
    exact (areJointlyIndepRV_sum_elim_decomp hre).1.reindex
      { toFun := fun i ↦ ⟨(i, j), rfl⟩
        invFun := fun u ↦ u.1.1
        left_inv := fun _ ↦ rfl
        right_inv := fun u ↦ Subtype.ext (Prod.ext rfl (Eq.symm u.2)) }
  have hInd_sum_col : AreJointlyIndepRV P (fun j ω ↦ ∑ i, X i j ω) :=
    hInd_col.comp_of_isFinSupp hP (fun _ v ↦ ∑ i, v i)
  rw [multidistRV_eq_of_jointIndep hP hInd_row]
  simp_rw [multidistRV_eq_of_jointIndep hP (hInd_each_col _), Finset.sum_sub_distrib]
  have hsum_ent : entropyRV P (fun ω ↦ ∑ i, fun j ↦ X i j ω) =
      ∑ j : κ, entropyRV P (fun ω ↦ ∑ i, X i j ω) := by
    have hfun : (fun ω ↦ ∑ i, fun j ↦ X i j ω) = (fun ω j ↦ ∑ i, X i j ω) := by
      funext ω j; exact Finset.sum_apply j Finset.univ (fun i ↦ fun j ↦ X i j ω)
    rw [hfun]
    exact entropyRV_pi_eq_sum_of_jointIndep hP hInd_sum_col
  have hrow_ent : ∀ i : ι, entropyRV P (fun ω j ↦ X i j ω) =
      ∑ j : κ, entropyRV P (X i j) := fun i ↦
    entropyRV_pi_eq_sum_of_jointIndep hP (hInd_each_row i)
  rw [hsum_ent]
  simp_rw [hrow_ent]
  rw [Finset.sum_comm, Finset.mul_sum]

private lemma condMultidistRV_indep_right {Ω G α β ι : Type*} [AddCommGroup G]
    [Fintype ι] [DecidableEq ι] {P : PMF Ω} (hP : IsFinSupp P)
    (X : ι → Ω → G) (W : ι → Ω → α) (Z : ι → Ω → β)
    (hInd_pair : AreJointlyIndepRV P (fun i ω ↦ (X i ω, (W i ω, Z i ω))))
    (hZ_ind : AreIndepRV P (fun ω i ↦ Z i ω) (fun ω i ↦ (X i ω, W i ω))) :
    condMultidistRV P X (fun i ω ↦ (W i ω, Z i ω)) = condMultidistRV P X W := by
  have hInd_XW : AreJointlyIndepRV P (fun i ω ↦ (X i ω, W i ω)) :=
    hInd_pair.comp_of_isFinSupp hP (fun _ p ↦ (p.1, p.2.1))
  rw [condMultidistRV_eq_of_jointIndep hP hInd_pair,
    condMultidistRV_eq_of_jointIndep hP hInd_XW]
  have hce_sum : condEntropyRV P (fun ω ↦ ∑ i, X i ω) (fun ω i ↦ (W i ω, Z i ω)) =
      condEntropyRV P (fun ω ↦ ∑ i, X i ω) (fun ω i ↦ W i ω) := by
    have h1 : condEntropyRV P (fun ω ↦ ∑ i, X i ω) (fun ω i ↦ (W i ω, Z i ω)) =
        condEntropyRV P (fun ω ↦ ∑ i, X i ω)
          (fun ω ↦ (fun i ↦ Z i ω, fun i ↦ W i ω)) :=
      (condEntropyRV_comp_right_of_injective hP
        (fun ω ↦ ∑ i, X i ω) (fun ω i ↦ (W i ω, Z i ω))
        (g := fun f ↦ (fun i ↦ (f i).2, fun i ↦ (f i).1))
        (fun f₁ f₂ h ↦ funext fun i ↦
          Prod.ext (congrFun (Prod.mk.inj h).2 i) (congrFun (Prod.mk.inj h).1 i))).symm
    have hmi : condMutualInfoRV P (fun ω ↦ ∑ i, X i ω) (fun ω i ↦ Z i ω)
        (fun ω i ↦ W i ω) = 0 := by
      have hZ_ind' := hZ_ind.comp id
        (fun g : ι → G × α ↦ (∑ i, (g i).1, fun i ↦ (g i).2))
      rw [condMutualInfoRV_eq_joint]
      have hXZ : entropyRV P (fun ω ↦ (∑ i, X i ω, fun i ↦ W i ω)) =
          condEntropyRV P (fun ω ↦ ∑ i, X i ω) (fun ω i ↦ W i ω) +
            entropyRV P (fun ω i ↦ W i ω) := by rw [condEntropyRV_apply]; ring
      have hZW : entropyRV P (fun ω ↦ (fun i ↦ Z i ω, fun i ↦ W i ω)) =
          entropyRV P (fun ω i ↦ Z i ω) + entropyRV P (fun ω i ↦ W i ω) :=
        (hZ_ind.comp id (fun g : ι → G × α ↦ fun i ↦ (g i).2)).entropyRV_prod hP
      have hXZW : entropyRV P (fun ω ↦ ((∑ i, X i ω, fun i ↦ Z i ω), fun i ↦ W i ω)) =
          entropyRV P (fun ω i ↦ Z i ω) +
            entropyRV P (fun ω ↦ (∑ i, X i ω, fun i ↦ W i ω)) := by
        have hswap : entropyRV P (fun ω ↦ ((∑ i, X i ω, fun i ↦ Z i ω), fun i ↦ W i ω)) =
            entropyRV P (fun ω ↦ (fun i ↦ Z i ω, (∑ i, X i ω, fun i ↦ W i ω))) := by
          rw [show (fun ω ↦ ((∑ i, X i ω, fun i ↦ Z i ω), fun i ↦ W i ω)) =
            (fun p : (ι → β) × (G × (ι → α)) ↦ ((p.2.1, p.1), p.2.2)) ∘
              (fun ω ↦ (fun i ↦ Z i ω, (∑ i, X i ω, fun i ↦ W i ω))) from rfl]
          exact entropyRV_comp_of_injOn P hP fun _ _ _ _ h ↦
            Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).2
              (Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).1 (Prod.mk.inj h).2)
        have hprod' := hZ_ind'.entropyRV_prod hP
        exact hswap.trans hprod'
      linarith only [hXZ, hZW, hXZW]
    rw [h1]
    rw [condMutualInfoRV_apply, condEntropyRV_prod_left P hP] at hmi
    linarith only [hmi]
  have hce_i : ∀ i : ι, condEntropyRV P (X i) (fun ω ↦ (W i ω, Z i ω)) =
      condEntropyRV P (X i) (W i) := fun i ↦ by
    have hZ_i : AreIndepRV P (Z i) (fun ω ↦ (X i ω, W i ω)) :=
      hZ_ind.comp (fun f ↦ f i) (fun g ↦ g i)
    have h1 : condEntropyRV P (X i) (fun ω ↦ (W i ω, Z i ω)) =
        condEntropyRV P (X i) (fun ω ↦ (Z i ω, W i ω)) :=
      (condEntropyRV_comp_right_of_injective hP (X i) (fun ω ↦ (W i ω, Z i ω))
        (g := Prod.swap) Prod.swap_injective).symm
    have hmi : condMutualInfoRV P (X i) (Z i) (W i) = 0 := by
      rw [condMutualInfoRV_eq_joint]
      have hXW : entropyRV P (fun ω ↦ (X i ω, W i ω)) =
          condEntropyRV P (X i) (W i) + entropyRV P (W i) := by rw [condEntropyRV_apply]; ring
      have hZW : entropyRV P (fun ω ↦ (Z i ω, W i ω)) =
          entropyRV P (Z i) + entropyRV P (W i) :=
        (hZ_i.comp id Prod.snd).entropyRV_prod hP
      have hXZW : entropyRV P (fun ω ↦ ((X i ω, Z i ω), W i ω)) =
          entropyRV P (Z i) + entropyRV P (fun ω ↦ (X i ω, W i ω)) := by
        have hswap : entropyRV P (fun ω ↦ ((X i ω, Z i ω), W i ω)) =
            entropyRV P (fun ω ↦ (Z i ω, (X i ω, W i ω))) := by
          rw [show (fun ω ↦ ((X i ω, Z i ω), W i ω)) =
            (fun p : β × (G × α) ↦ ((p.2.1, p.1), p.2.2)) ∘
              (fun ω ↦ (Z i ω, (X i ω, W i ω))) from rfl]
          exact entropyRV_comp_of_injOn P hP fun _ _ _ _ h ↦
            Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).2
              (Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).1 (Prod.mk.inj h).2)
        rw [hswap, hZ_i.entropyRV_prod hP]
      linarith only [hXW, hZW, hXZW]
    rw [h1]
    rw [condMutualInfoRV_apply, condEntropyRV_prod_left P hP] at hmi
    linarith only [hmi]
  rw [hce_sum]
  simp_rw [hce_i]

private abbrev corTower (G : Type*) (m : ℕ) : Fin (m + 1) → Type _ := fun j ↦ Fin j.1 → G

private def corTowerHom (G : Type*) [AddCommGroup G] {m : ℕ} (d : Fin m) :
    corTower G m d.succ →+ corTower G m d.castSucc where
  toFun v k :=
    have hk_lt : k.1 < d.1 := k.2
    have hd_succ : d.1 + 1 = d.succ.1 := rfl
    if hk : k.1 + 1 < d.1 then v ⟨k.1, by omega⟩
    else v ⟨k.1, by omega⟩ + v ⟨d.1, by omega⟩
  map_zero' := by ext k; simp
  map_add' u v := by
    ext k
    dsimp only [Pi.add_apply]
    split_ifs <;> abel

private lemma iterHom_corTowerHom_apply (G : Type*) [AddCommGroup G] {m : ℕ}
    (d : Fin (m + 1)) (x : Fin m → G) (k : Fin d.1) :
    iterHom (G := corTower G m) (corTowerHom G (m := m)) d x k =
      if k.1 + 1 < d.1 then x ⟨k.1, by omega⟩
      else ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ k.1 ≤ j.1), x j := by
  let π := iterHom (G := corTower G m) (corTowerHom G (m := m))
  have hcast_apply : ∀ (d₁ d₂ : Fin (m + 1)) (hd : d₁ = d₂) (k : Fin d₁.1),
      π d₁ x k = π d₂ x ⟨k.1, hd ▸ k.2⟩ := by
    intro d₁ d₂ hd k; subst hd; rfl
  have hpi_congr : ∀ (d₁ d₂ : Fin (m + 1)) (hd : d₁ = d₂),
      π d₁ x = finHomCast (G := corTower G m) hd.symm (π d₂ x) :=
    fun d₁ d₂ hd ↦ iterHom_congr (G := corTower G m) (corTowerHom G (m := m)) hd x
  have hfin_apply : ∀ {d₁ d₂ : Fin (m + 1)} (hd : d₁ = d₂)
      (v : corTower G m d₂) (u : Fin d₁.1),
      finHomCast (G := corTower G m) hd.symm v u = v ⟨u.1, hd ▸ u.2⟩ := by
    intro d₁ d₂ hd v u; subst hd; rfl
  have hind : ∀ (r : ℕ) (hr : r ≤ m) (k : Fin (m - r)),
      π ⟨m - r, by omega⟩ x k =
        if k.1 + 1 < m - r then x ⟨k.1, by omega⟩
        else ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ k.1 ≤ j.1), x j := by
    intro r
    induction r with
    | zero =>
      intro _ k
      have hlast : (⟨m - 0, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp)
      have hk_eq : (⟨k.1, by omega⟩ : Fin m) = k := Fin.ext rfl
      rw [hcast_apply _ _ hlast]
      change iterHom (G := corTower G m) (corTowerHom G (m := m)) (Fin.last m) x ⟨k.1, _⟩ = _
      rw [iterHom_last, AddMonoidHom.id_apply]
      by_cases hlt : k.1 + 1 < m - 0
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, hk_eq]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt]
        have hsing : Finset.univ.filter (fun j : Fin m ↦ k.1 ≤ j.1) = {k} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]; omega
        rw [hsing, Finset.sum_singleton, hk_eq]
    | succ r ih =>
      intro hr k
      let dr : Fin m := ⟨m - (r + 1), by omega⟩
      have hcast : (⟨m - (r + 1), by omega⟩ : Fin (m + 1)) = dr.castSucc := Fin.ext rfl
      have hsucc : dr.succ = ⟨m - r, by omega⟩ := Fin.ext (by simp [dr]; omega)
      rw [hcast_apply _ _ hcast]
      change iterHom (G := corTower G m) (corTowerHom G (m := m)) dr.castSucc x ⟨k.1, _⟩ = _
      rw [iterHom_castSucc, AddMonoidHom.comp_apply]
      change (corTowerHom G dr) (π dr.succ x) ⟨k.1, _⟩ = _
      rw [hpi_congr _ _ hsucc]
      dsimp only [corTowerHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      by_cases hlt : k.1 + 1 < dr.1
      · simp only [hlt, ↓reduceDIte]
        rw [hfin_apply hsucc,
          ih (by omega) ⟨k.1, by omega⟩,
          ite_eq_left_iff.mpr fun h ↦ by dsimp only at h; dsimp only [dr] at hlt; omega,
          ite_eq_left_iff.mpr fun h ↦ absurd (by dsimp only [dr] at hlt; omega) h]
      · simp only [hlt, ↓reduceDIte]
        have hk_bound : k.1 < m - (r + 1) := k.2
        have hdr_val : dr.1 = m - (r + 1) := rfl
        rw [hfin_apply hsucc, hfin_apply hsucc,
          ih (by omega) ⟨k.1, by omega⟩, ih (by omega) ⟨dr.1, by omega⟩,
          ite_eq_left_iff.mpr fun h ↦ by dsimp only at h; omega,
          ite_eq_right_iff.mpr fun h ↦ by dsimp only at h; omega,
          ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
        dsimp only
        have hsplit : Finset.univ.filter (fun j : Fin m ↦ k.1 ≤ j.1) =
            insert ⟨k.1, by omega⟩
              (Finset.univ.filter (fun j : Fin m ↦ dr.1 ≤ j.1)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        have hnotmem : (⟨k.1, by omega⟩ : Fin m) ∉
            Finset.univ.filter (fun j : Fin m ↦ dr.1 ≤ j.1) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [hsplit, Finset.sum_insert hnotmem]
  have hd_eq : (⟨m - (m - d.1), by omega⟩ : Fin (m + 1)) = d := by
    have := d.2; exact Fin.ext (by simp only; omega)
  have hres := hind (m - d.1) (by omega) ⟨k.1, by omega⟩
  rw [hcast_apply _ _ hd_eq] at hres
  dsimp only at hres
  have hk' : (⟨k.1, by omega⟩ : Fin d.1) = k := Fin.ext rfl
  rw [hk'] at hres
  have hite : (if k.1 + 1 < m - (m - d.1) then x ⟨k.1, by omega⟩
      else ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ k.1 ≤ j.1), x j) =
      (if k.1 + 1 < d.1 then x ⟨k.1, by omega⟩
      else ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ k.1 ≤ j.1), x j) := by
    have := d.2; split_ifs <;> first | rfl | (exfalso; omega)
  exact hres.trans hite

private lemma corTowerHom_step0 {Ω G : Type*} [AddCommGroup G] {m : ℕ} (hm : 2 ≤ m)
    {P : PMF Ω} (hP : IsFinSupp P) (X : Fin m → Fin m → Ω → G) :
    condMultidistRV P
      (fun i ω ↦ iterHom (G := corTower G m) (corTowerHom G (m := m))
        (⟨0, by omega⟩ : Fin m).succ (fun j ↦ X i j ω))
      (fun i ω ↦ iterHom (G := corTower G m) (corTowerHom G (m := m))
        (⟨0, by omega⟩ : Fin m).castSucc (fun j ↦ X i j ω)) =
      multidistRV P (fun i ω ↦ ∑ j, X i j ω) := by
  have hc : (⟨0, by omega⟩ : Fin m).castSucc = (0 : Fin (m + 1)) := Fin.ext rfl
  have hs : (⟨0, by omega⟩ : Fin m).succ = ⟨1, by omega⟩ := Fin.ext rfl
  have : Subsingleton (corTower G m 0) := ⟨fun a b ↦ funext fun i ↦ Fin.elim0 i⟩
  rw [hc, hs, condMultidistRV_of_subsingleton]
  let e1 : (Fin 1 → G) ≃+ G :=
    { toFun := fun v ↦ v 0
      invFun := fun g _ ↦ g
      left_inv := fun v ↦ funext fun k ↦ by
        have hk0 : k = 0 := Fin.ext (by omega)
        subst hk0; rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  have hfun : (fun i ω ↦ iterHom (G := corTower G m) (corTowerHom G (m := m))
      ⟨1, by omega⟩ (fun j ↦ X i j ω)) =
      (fun i ω ↦ e1.symm (∑ j, X i j ω)) := by
    funext i ω k
    have hk_bound : k.1 < 1 := k.2
    simp only [Fin.val_mk] at hk_bound
    rw [iterHom_corTowerHom_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by simp only [Fin.val_mk]; omega)]
    have hall : Finset.univ.filter (fun j : Fin m ↦ k.1 ≤ j.1) = Finset.univ := by ext j; simp
    rw [hall]; rfl
  rw [hfun]
  let hp1 : ∀ i, IsFinSupp (P.map fun ω ↦ e1.symm (∑ j, X i j ω)) := fun i ↦ hP.map _
  let hp2 : ∀ i, IsFinSupp (P.map fun ω ↦ ∑ j, X i j ω) := fun i ↦ hP.map _
  rw [multidistRV_apply, multidistRV_apply, multidistPMF_eq hp1, multidistPMF_eq hp2]
  have hsum_law : ((prodFinsetPMF hp1).map fun x : Fin m → (Fin 1 → G) ↦ ∑ i, x i) =
      ((prodFinsetPMF hp2).map fun x : Fin m → G ↦ ∑ i, x i).map e1.symm := by
    have hprod : (prodFinsetPMF hp2).map (fun (x : Fin m → G) (i : Fin m) ↦ e1.symm (x i)) =
        prodFinsetPMF hp1 := by
      have h1 := prodFinsetPMF_map_coord hp2 (fun _ ↦ e1.symm)
      refine h1.trans ?_
      congr 1; funext i; rw [PMF.map_comp]; rfl
    rw [← hprod, PMF.map_comp, PMF.map_comp]
    congr 1; funext x; exact (map_sum e1.symm x Finset.univ).symm
  have hent_i : ∀ i : Fin m, entropyPMF (P.map fun ω ↦ e1.symm (∑ j, X i j ω)) =
      entropyPMF (P.map fun ω ↦ ∑ j, X i j ω) := fun i ↦ by
    have hm_i : (P.map fun ω ↦ e1.symm (∑ j, X i j ω)) =
        (P.map fun ω ↦ ∑ j, X i j ω).map e1.symm := by rw [PMF.map_comp]; rfl
    rw [hm_i]
    exact entropyPMF_map_of_injOn (hp2 i) e1.symm.injective.injOn
  rw [hsum_law, entropyPMF_map_of_injOn ((isFinSupp_prodFinsetPMF hp2).map _)
    e1.symm.injective.injOn]
  congr 1; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ hent_i i

private lemma corTowerHom_step_succ {Ω G : Type*} [AddCommGroup G] {m : ℕ}
    {P : PMF Ω} (hP : IsFinSupp P) {X : Fin m → Fin m → Ω → G}
    (hInd : AreJointlyIndepRV P (fun p : Fin m × Fin m ↦ X p.1 p.2))
    (j : Fin m) (hj : j.1 + 1 < m) :
    condMultidistRV P
      (fun i ω ↦ iterHom (G := corTower G m) (corTowerHom G (m := m))
        ⟨j.1 + 2, by omega⟩ (fun r ↦ X i r ω))
      (fun i ω ↦ iterHom (G := corTower G m) (corTowerHom G (m := m))
        ⟨j.1 + 1, by omega⟩ (fun r ↦ X i r ω)) =
      condMultidistRV P (fun i ↦ X i j)
        (fun i ω ↦ ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ j.1 ≤ k.1), X i k ω) := by
  let ψ : G × (Fin (j.1 + 1) → G) →+ (Fin (j.1 + 2) → G) :=
    { toFun := fun ⟨x, y⟩ k ↦
        if hk1 : k.1 < j.1 then y ⟨k.1, by omega⟩
        else if hk2 : k.1 = j.1 then x
        else y ⟨j.1, by omega⟩ - x
      map_zero' := by ext k; simp
      map_add' := fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ↦ by
        ext k; dsimp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; split_ifs <;> abel }
  have hψ_inj : ∀ y : Fin (j.1 + 1) → G, Function.Injective (fun x : G ↦ ψ (x, y)) := by
    intro y x₁ x₂ h
    have hv := congrFun h ⟨j.1, by omega⟩
    simp only [ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, lt_irrefl, ↓reduceDIte] at hv
    exact hv
  have hsucc_eq : ∀ i ω,
      iterHom (G := corTower G m) (corTowerHom G (m := m))
        ⟨j.1 + 2, by omega⟩ (fun r ↦ X i r ω) =
        ψ (X i j ω, iterHom (G := corTower G m) (corTowerHom G (m := m))
          ⟨j.1 + 1, by omega⟩ (fun r ↦ X i r ω)) := by
    intro i ω; ext k
    have hk_bound : k.1 < j.1 + 2 := k.2
    simp only [Fin.val_mk] at hk_bound
    rw [iterHom_corTowerHom_apply]
    dsimp only [ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    by_cases hk1 : k.1 < j.1
    · simp only [hk1, ↓reduceDIte]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h,
        iterHom_corTowerHom_apply,
        ite_eq_left_iff.mpr fun h ↦ by dsimp only at h; omega]
    · simp only [hk1, ↓reduceDIte]
      by_cases hk2 : k.1 = j.1
      · simp only [hk2, ↓reduceDIte]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]
      · simp only [hk2, ↓reduceDIte]
        have hk_eq : k.1 = j.1 + 1 := by omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
          iterHom_corTowerHom_apply,
          ite_eq_right_iff.mpr fun h ↦ by dsimp only at h; omega]
        have hsplit : Finset.univ.filter (fun r : Fin m ↦ j.1 ≤ r.1) =
            insert j (Finset.univ.filter (fun r : Fin m ↦ k.1 ≤ r.1)) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        have hnotmem : j ∉ Finset.univ.filter (fun r : Fin m ↦ k.1 ≤ r.1) := by simp; omega
        rw [hsplit, Finset.sum_insert hnotmem]
        abel
  have hstep1 : condMultidistRV P
      (fun i ω ↦ iterHom (G := corTower G m) (corTowerHom G (m := m))
        ⟨j.1 + 2, by omega⟩ (fun r ↦ X i r ω))
      (fun i ω ↦ iterHom (G := corTower G m) (corTowerHom G (m := m))
        ⟨j.1 + 1, by omega⟩ (fun r ↦ X i r ω)) =
      condMultidistRV P (fun i ↦ X i j)
        (fun i ω ↦ iterHom (G := corTower G m) (corTowerHom G (m := m))
          ⟨j.1 + 1, by omega⟩ (fun r ↦ X i r ω)) := by
    have hfun : (fun i ω ↦ iterHom (G := corTower G m) (corTowerHom G (m := m))
        ⟨j.1 + 2, by omega⟩ (fun r ↦ X i r ω)) =
        (fun i ω ↦ ψ (X i j ω, iterHom (G := corTower G m) (corTowerHom G (m := m))
          ⟨j.1 + 1, by omega⟩ (fun r ↦ X i r ω))) := by
      funext i ω; exact hsucc_eq i ω
    rw [hfun]
    exact condMultidistRV_comp_left_addHom_of_injective hP (fun i ↦ X i j) _ ψ hψ_inj
  rw [hstep1]
  let W : Fin m → Ω → G := fun i ω ↦
    ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ j.1 ≤ k.1), X i k ω
  let Z : Fin m → Ω → (Fin j.1 → G) := fun i ω r ↦ X i ⟨r.1, by omega⟩ ω
  let eSplit : (Fin (j.1 + 1) → G) ≃ G × (Fin j.1 → G) :=
    { toFun := fun y ↦ (y ⟨j.1, by omega⟩, fun r : Fin j.1 ↦ y ⟨r.1, by omega⟩)
      invFun := fun ⟨w, z⟩ k ↦ if hk : k.1 < j.1 then z ⟨k.1, hk⟩ else w
      left_inv := fun y ↦ funext fun k ↦ by
        by_cases hk : k.1 < j.1
        · simp [hk]
        · have hkj : k = ⟨j.1, by omega⟩ := Fin.ext (by dsimp only; have := k.2; omega)
          rw [hkj]; simp
      right_inv := fun ⟨w, z⟩ ↦ Prod.ext (by simp) (funext fun r ↦ by simp [r.2]) }
  have hsplit_Y : (fun i ω ↦ iterHom (G := corTower G m) (corTowerHom G (m := m))
      ⟨j.1 + 1, by omega⟩ (fun r ↦ X i r ω)) =
      (fun i ω ↦ eSplit.symm (W i ω, Z i ω)) := by
    funext i ω
    apply eSplit.injective
    rw [eSplit.apply_symm_apply]
    ext
    · simp only [eSplit, Equiv.coe_fn_mk]
      rw [iterHom_corTowerHom_apply]
      simp only [lt_irrefl, ↓reduceIte]
      rfl
    · rename_i r
      have hr_bound : r.1 < j.1 := r.2
      simp only [eSplit, Equiv.coe_fn_mk]
      rw [iterHom_corTowerHom_apply,
        ite_eq_left_iff.mpr fun h ↦ by dsimp only at h; omega]
  rw [hsplit_Y, condMultidistRV_comp_right_of_injective hP (fun i ↦ X i j)
    (fun i ω ↦ (W i ω, Z i ω)) (g := eSplit.symm) eSplit.symm.injective]
  let pPred : Fin m × Fin m → Prop := fun p ↦ p.2.1 < j.1
  have hre := hInd.reindex (Equiv.sumCompl pPred)
  have hsum_eq : (fun u ↦ (fun p : Fin m × Fin m ↦ X p.1 p.2) (Equiv.sumCompl pPred u)) =
      Sum.elim (fun u : {p : Fin m × Fin m // pPred p} ↦ X u.1.1 u.1.2)
        (fun u : {p : Fin m × Fin m // ¬ pPred p} ↦ X u.1.1 u.1.2) := by
    funext u; cases u <;> rfl
  rw [hsum_eq] at hre
  have hdecomp := areJointlyIndepRV_sum_elim_decomp hre
  have hZ_ind : AreIndepRV P (fun ω i ↦ Z i ω) (fun ω i ↦ (X i j ω, W i ω)) := by
    let φL : (∀ u : {p : Fin m × Fin m // pPred p}, G) → (Fin m → (Fin j.1 → G)) :=
      fun g i r ↦ g ⟨(i, ⟨r.1, by omega⟩), r.2⟩
    let φR : (∀ u : {p : Fin m × Fin m // ¬ pPred p}, G) → (Fin m → G × G) :=
      fun g i ↦ (g ⟨(i, j), by simp [pPred]⟩,
        ∑ k ∈ (Finset.univ.filter (fun k : Fin m ↦ j.1 ≤ k.1)).attach,
          g ⟨(i, k.1), by
            have hk := (Finset.mem_filter.mp k.2).2
            simp [pPred]; omega⟩)
    have hL_eq : (fun ω i ↦ Z i ω) =
        φL ∘ (fun ω (u : {p : Fin m × Fin m // pPred p}) ↦
          Sum.elim (fun u : {p : Fin m × Fin m // pPred p} ↦ X u.1.1 u.1.2)
            (fun u : {p : Fin m × Fin m // ¬ pPred p} ↦ X u.1.1 u.1.2) (Sum.inl u) ω) := rfl
    have hR_eq : (fun ω i ↦ (X i j ω, W i ω)) =
        φR ∘ (fun ω (u : {p : Fin m × Fin m // ¬ pPred p}) ↦
          Sum.elim (fun u : {p : Fin m × Fin m // pPred p} ↦ X u.1.1 u.1.2)
            (fun u : {p : Fin m × Fin m // ¬ pPred p} ↦ X u.1.1 u.1.2) (Sum.inr u) ω) := by
      funext ω i; ext
      · rfl
      · exact (Finset.sum_attach (Finset.univ.filter (fun k : Fin m ↦ j.1 ≤ k.1))
          (fun k ↦ X i k ω)).symm
    rw [hL_eq, hR_eq]
    exact hdecomp.2.2.comp φL φR
  have hInd_XWZ : AreJointlyIndepRV P (fun i ω ↦ (X i j ω, (W i ω, Z i ω))) := by
    have hInd_cols : AreJointlyIndepRV P (fun i ω (k : Fin m) ↦ X i k ω) := hInd.curry hP
    convert hInd_cols.comp_of_isFinSupp hP (fun (_ : Fin m) (v : Fin m → G) ↦
      (v j, (∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ j.1 ≤ k.1), v k,
        fun r : Fin j.1 ↦ v ⟨r.1, by omega⟩)))
  exact condMultidistRV_indep_right hP (fun i ↦ X i j) W Z hInd_XWZ hZ_ind

private lemma corTowerHom_mi {Ω G : Type*} [AddCommGroup G] {m : ℕ} (hm : 2 ≤ m)
    {P : PMF Ω} (hP : IsFinSupp P) (X : Fin m → Fin m → Ω → G) :
    condMutualInfoRV P (fun ω ↦ ∑ i, fun j ↦ X i j ω)
      (fun ω i ↦ iterHom (G := corTower G m) (corTowerHom G (m := m))
        ⟨1, by omega⟩ (fun j ↦ X i j ω))
      (fun ω ↦ iterHom (G := corTower G m) (corTowerHom G (m := m))
        ⟨1, by omega⟩ (∑ i, fun j ↦ X i j ω)) =
      condMutualInfoRV P (fun ω j ↦ ∑ i, X i j ω) (fun ω i ↦ ∑ j, X i j ω)
        (fun ω ↦ ∑ i, ∑ j, X i j ω) := by
  let e1 : (Fin 1 → G) ≃+ G :=
    { toFun := fun v ↦ v 0
      invFun := fun g _ ↦ g
      left_inv := fun v ↦ funext fun k ↦ by
        have hk0 : k = 0 := Fin.ext (by omega)
        subst hk0; rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  have h1 : (fun ω ↦ ∑ i, fun j ↦ X i j ω) = (fun ω j ↦ ∑ i, X i j ω) := by
    funext ω j; exact Finset.sum_apply j Finset.univ (fun i ↦ fun j ↦ X i j ω)
  have h2 : (fun ω i ↦ iterHom (G := corTower G m) (corTowerHom G (m := m))
      ⟨1, by omega⟩ (fun j ↦ X i j ω)) =
      (fun ω ↦ (fun f : Fin m → G ↦ fun i ↦ e1.symm (f i)) (fun i ↦ ∑ j, X i j ω)) := by
    funext ω i k
    have hk_bound : k.1 < 1 := k.2
    simp only [Fin.val_mk] at hk_bound
    rw [iterHom_corTowerHom_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by simp only [Fin.val_mk]; omega)]
    have hall : Finset.univ.filter (fun j : Fin m ↦ k.1 ≤ j.1) = Finset.univ := by ext j; simp
    rw [hall]; rfl
  have h3 : (fun ω ↦ iterHom (G := corTower G m) (corTowerHom G (m := m))
      ⟨1, by omega⟩ (∑ i, fun j ↦ X i j ω)) =
      (fun ω ↦ e1.symm (∑ i, ∑ j, X i j ω)) := by
    funext ω k
    have hk_bound : k.1 < 1 := k.2
    simp only [Fin.val_mk] at hk_bound
    rw [iterHom_corTowerHom_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by simp only [Fin.val_mk]; omega)]
    have hall : Finset.univ.filter (fun j : Fin m ↦ k.1 ≤ j.1) = Finset.univ := by ext j; simp
    rw [hall]; simp only [e1]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact Finset.sum_apply i Finset.univ (fun r ↦ fun j ↦ X r j ω)
  rw [h1, h2, h3]
  exact condMutualInfoRV_comp_of_injective hP _ _ _
    Function.injective_id
    (fun f₁ f₂ h ↦ funext fun i ↦ e1.symm.injective (congrFun h i))
    e1.symm.injective

/-- **Row-sum vs. column-sum conditional mutual information bound**:
for $m \ge 2$ and jointly independent $G$-valued random variables $X_{i,j}$ ($1 \le i, j \le m$),
$$
  \mathbf{I}\!\left[\Bigl(\sum_{i=1}^m X_{i,j}\Bigr)_{j=1}^m :
    \Bigl(\sum_{j=1}^m X_{i,j}\Bigr)_{i=1}^m \,\middle|\,
    \sum_{i=1}^m \sum_{j=1}^m X_{i,j}\right]
  \le \sum_{j=1}^{m-1} \Bigl(\mathrm{D}[(X_{i,j})_{i=1}^m] -
    \mathrm{D}[(X_{i,j})_{i=1}^m \mid (X_{i,j} + \dots + X_{i,m})_{i=1}^m]\Bigr)
    + \mathrm{D}[(X_{i,m})_{i=1}^m]
    - \mathrm{D}\!\left[\Bigl(\sum_{j=1}^m X_{i,j}\Bigr)_{i=1}^m\right].
$$ -/
theorem cor_multid {Ω G : Type*} [AddCommGroup G] {m : ℕ} (hm : 2 ≤ m)
    {P : PMF Ω} (hP : IsFinSupp P) {X : Fin m → Fin m → Ω → G}
    (hInd : AreJointlyIndepRV P (fun p : Fin m × Fin m ↦ X p.1 p.2)) :
    condMutualInfoRV P (fun ω j ↦ ∑ i, X i j ω) (fun ω i ↦ ∑ j, X i j ω)
      (fun ω ↦ ∑ i, ∑ j, X i j ω) ≤
      (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 + 1 < m),
        (multidistRV P (fun i ↦ X i j) -
          condMultidistRV P (fun i ↦ X i j)
            (fun i ω ↦ ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ j.1 ≤ k.1), X i k ω))) +
      (multidistRV P (fun i ↦ X i ⟨m - 1, by omega⟩) -
        multidistRV P (fun i ω ↦ ∑ j, X i j ω)) := by
  have hsub0 : Subsingleton (corTower G m 0) :=
    ⟨fun a b ↦ funext fun i ↦ Fin.elim0 i⟩
  let Xrow : Fin m → Ω → (Fin m → G) := fun i ω j ↦ X i j ω
  have hInd_row : AreJointlyIndepRV P Xrow := hInd.curry hP
  have hiter := multidist_chain_rule_iter_ge (G := corTower G m) (by omega : 1 ≤ m)
    (corTowerHom G (m := m)) hP hInd_row
  have hlhs_eq : multidistRV P Xrow =
      (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 + 1 < m),
        multidistRV P (fun i ↦ X i j)) +
      multidistRV P (fun i ↦ X i ⟨m - 1, by omega⟩) := by
    rw [multidistRV_pi hP hInd]
    let jlast : Fin m := ⟨m - 1, by omega⟩
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun j : Fin m ↦ multidistRV P (fun i ↦ X i j)) (Finset.mem_univ jlast)
    have herase : Finset.univ.erase jlast =
        Finset.univ.filter (fun j : Fin m ↦ j.1 + 1 < m) := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, true_and, Finset.mem_filter]
      constructor
      · intro hne
        have hne' : j.1 ≠ m - 1 := fun hv ↦ hne (Fin.ext hv)
        have hlt : j.1 < m - 1 := Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt j.2) hne'
        exact Nat.lt_sub_iff_add_lt.mp hlt
      · intro hlt heq
        have hv : j.1 = jlast.1 := congrArg Fin.val heq
        dsimp only [jlast] at hv
        have hlt' : j.1 < m - 1 := Nat.lt_sub_iff_add_lt.mpr hlt
        omega
    rw [← hsplit, herase, add_comm]
  have hsum_steps :
      (∑ d : Fin m, condMultidistRV P
        (fun i ω ↦ iterHom (G := corTower G m) (corTowerHom G (m := m)) d.succ (Xrow i ω))
        (fun i ω ↦ iterHom (G := corTower G m) (corTowerHom G (m := m)) d.castSucc (Xrow i ω))) =
      multidistRV P (fun i ω ↦ ∑ j, X i j ω) +
      ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 + 1 < m),
        condMultidistRV P (fun i ↦ X i j)
          (fun i ω ↦ ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ j.1 ≤ k.1), X i k ω) := by
    let d0 : Fin m := ⟨0, by omega⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ d0)]
    have hstep0 :
        condMultidistRV P
          (fun i ω ↦ iterHom (G := corTower G m) (corTowerHom G (m := m)) d0.succ (Xrow i ω))
          (fun i ω ↦ iterHom (G := corTower G m) (corTowerHom G (m := m)) d0.castSucc (Xrow i ω)) =
        multidistRV P (fun i ω ↦ ∑ j, X i j ω) :=
      corTowerHom_step0 hm hP X
    rw [hstep0]
    congr 1
    refine Finset.sum_bij
      (fun (d : Fin m) (hd : d ∈ Finset.univ.erase d0) ↦
        (⟨d.1 - 1, by
          have hne : d.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hd).1 (Fin.ext h0)
          omega⟩ : Fin m))
      ?_ ?_ ?_ ?_
    · intro d hd
      have hne : d.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hd).1 (Fin.ext h0)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := d.2; omega
    · intro d₁ hd₁ d₂ hd₂ h
      have hne1 : d₁.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hd₁).1 (Fin.ext h0)
      have hne2 : d₂.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hd₂).1 (Fin.ext h0)
      have hv : d₁.1 - 1 = d₂.1 - 1 := congrArg Fin.val h
      have := d₁.2; have := d₂.2; omega
    · intro j hj
      have hjlt : j.1 + 1 < m := (Finset.mem_filter.mp hj).2
      refine ⟨⟨j.1 + 1, hjlt⟩,
        Finset.mem_erase.mpr ⟨fun heq ↦ by
          have hv : j.1 + 1 = 0 := congrArg Fin.val heq
          omega, Finset.mem_univ _⟩,
        Fin.ext (by dsimp only; omega)⟩
    · intro d hd
      have hne : d.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hd).1 (Fin.ext h0)
      let j : Fin m := ⟨d.1 - 1, by omega⟩
      have hj : j.1 = d.1 - 1 := rfl
      have hd_cast : d.castSucc = ⟨j.1 + 1, by omega⟩ :=
        Fin.ext (by simp only [Fin.val_castSucc]; omega)
      have hd_succ : d.succ = ⟨j.1 + 2, by omega⟩ :=
        Fin.ext (by simp only [Fin.val_succ]; omega)
      rw [hd_cast, hd_succ]
      exact corTowerHom_step_succ hP hInd j (by omega)
  rw [hlhs_eq, hsum_steps] at hiter
  have hmi0 :
      condMutualInfoRV P (fun ω ↦ ∑ i, Xrow i ω)
        (fun ω i ↦ iterHom (G := corTower G m) (corTowerHom G (m := m))
          ⟨1, by omega⟩ (Xrow i ω))
        (fun ω ↦ iterHom (G := corTower G m) (corTowerHom G (m := m))
          ⟨1, by omega⟩ (∑ i, Xrow i ω)) =
      condMutualInfoRV P (fun ω j ↦ ∑ i, X i j ω) (fun ω i ↦ ∑ j, X i j ω)
        (fun ω ↦ ∑ i, ∑ j, X i j ω) :=
    corTowerHom_mi hm hP X
  rw [Finset.sum_sub_distrib]
  linarith only [hiter, hmi0]

end MultidistanceCorollary

end Papers.arxiv_2404_02244

end
