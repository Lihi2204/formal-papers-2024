module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingbo Hua, "A Simple Method for Secret-Key
   Generation Between Mobile Users Across Networks", arXiv:2410.02964,
   https://arxiv.org/abs/2410.02964, DOI: https://doi.org/10.1016/j.sigpro.2024.109744. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_02964.Defs
public import CslibFrontier.Probability.MutualInformation
import Papers.arxiv_2410_02964.IndependentAAA
import CslibFrontier.Probability.Entropy.Pi
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Capacity Benchmark, Maurer's Bounds, and Wyner's Wiretap Connection

Formalizes Sections 3.1–3.3 (`main.tex:180–238`) of Yingbo Hua, *A Simple Method for Secret-Key
Generation Between Mobile Users Across Networks* (`arXiv:2410.02964`):

* **Section 3.1 (`\label{eq:optimal}`, `main.tex:188–201`)**: the total stream equivocation
  `H(𝒳_j | ℰ_j) = ∑_{i=1}^j H(X_i | E_i) = ∑_{i=1}^j μ_i`, the optimality gap
  `ε_j ≤ H(𝒳_j | ℰ_j)`, and the conservative-estimate comparison showing `∑ μ'_i < ε_j`.
* **Section 3.2 (Maurer's theory, `main.tex:217–227`)**: exact identities for Maurer's lower bound
  `l = I(𝒳_j; 𝒳_j) - I(𝒳_j; ℰ_j)` and upper bound `u = I(𝒳_j; 𝒳_j | ℰ_j)`, showing
  `l = u = H(𝒳_j | ℰ_j) = ∑_{i=1}^j μ_i`.
* **Section 3.3 (Wyner's theory, `main.tex:229–238`)**: exact identity for the abstract wiretap
  secrecy rate `I(𝒮_j; 𝒳_j, 𝒮_j ⊕ 𝒳_j) - I(𝒮_j; ℰ_j, 𝒮_j ⊕ 𝒳_j) = ∑_{i=1}^j μ_i`.
-/

public section

namespace Papers.arxiv_2410_02964

open scoped unitInterval
open Cslib.Probability.PMF

/-! ### Section 3.1: Total equivocation `H(𝒳_j | ℰ_j)` and optimality gap -/

/-- **Section 3.1, eq. `(eq:optimal)` (`main.tex:188`)**:
`H(𝒳_j | ℰ_j) = ∑_{i=1}^j H(X_i | E_i)`. -/
theorem streamEquivocation_eq_sum_single {j : ℕ} (μ : Fin j → I) :
    conditionalEntropy (indepStreamJoint μ) = ∑ i, conditionalEntropy (singleBitJoint (μ i)) := by
  rw [indepStreamJoint_eq_pi_map, conditionalEntropy]
  have hinj : Function.Injective (fun ω : Fin j → Option Bool × Bool ↦
      (fun i ↦ (ω i).1, fun i ↦ (ω i).2)) := by
    intro ω₁ ω₂ h
    funext i
    exact Prod.ext (congrFun (Prod.mk.inj h).1 i) (congrFun (Prod.mk.inj h).2 i)
  rw [entropy_map_of_injective _ hinj, entropy_pi]
  have hfst : (((pi fun i ↦ singleBitJoint (μ i)).map
      fun ω ↦ (fun i ↦ (ω i).1, fun i ↦ (ω i).2)).map Prod.fst) =
      pi fun i ↦ (singleBitJoint (μ i)).map Prod.fst := by
    rw [PMF.map_comp, pi_map]
    rfl
  rw [hfst, entropy_pi, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [conditionalEntropy]

/-- **Section 3.1, eq. `(eq:optimal)` (`main.tex:188`)**:
`H(𝒳_j | ℰ_j) = ∑_{i=1}^j μ_i`. -/
theorem streamEquivocation_eq_sum {j : ℕ} (μ : Fin j → I) :
    conditionalEntropy (indepStreamJoint μ) = ∑ i, (μ i : ℝ) := by
  rw [streamEquivocation_eq_sum_single]
  exact Finset.sum_congr rfl fun i _ ↦ conditionalEntropy_singleBitJoint (μ i)

/-- **Optimality gap (`main.tex:191`)**: the single-bit AAA equivocation never exceeds the total
stream equivocation `H(𝒳_j | ℰ_j) = ∑_{i=1}^j μ_i`. -/
theorem singleBitEquivocation_le_streamEquivocation {j : ℕ} (μ : Fin j → I) :
    singleBitEquivocation μ ≤ conditionalEntropy (indepStreamJoint μ) := by
  rw [singleBitEquivocation_eq_conditionalEntropy, indepKeyJoint_eq_map,
    conditionalEntropy, conditionalEntropy]
  have hfst : ((indepStreamJoint μ).map fun p ↦ (p.1, xorBits p.2)).map Prod.fst =
      (indepStreamJoint μ).map Prod.fst := by
    rw [PMF.map_comp]
    rfl
  rw [hfst]
  linarith [entropy_map_le (indepStreamJoint μ) (fun p ↦ (p.1, xorBits p.2))]

/-- **Conservative-estimate comparison (`main.tex:201`)**: if `μ_{i₀} = 1` for some `i₀`
(e.g., `μ = (0, 1, 0, …, 0)`) and every conservative estimate satisfies `μ'_i < 1 / j`, then
`∑_{i=1}^j μ'_i < 1 = ε_j`. -/
theorem conservativeEstimate_lt_singleBitEquivocation {j : ℕ} (hj : 0 < j)
    (μ μ' : Fin j → I) (hμ : ∃ i₀, (μ i₀ : ℝ) = 1)
    (hμ' : ∀ i, (μ' i : ℝ) < 1 / (j : ℝ)) :
    ∑ i, (μ' i : ℝ) < singleBitEquivocation μ := by
  obtain ⟨i₀, hi₀⟩ := hμ
  rw [singleBitEquivocation_eq]
  have hprod : ∏ i, (1 - (μ i : ℝ)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
  rw [hprod, sub_zero]
  have hne : (Finset.univ : Finset (Fin j)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  calc
    ∑ i : Fin j, (μ' i : ℝ) < ∑ _ : Fin j, (1 / (j : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty hne fun i _ ↦ hμ' i
    _ = 1 := by
      have hjne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hj)
      simp [Finset.sum_const, hjne]

/-! ### Section 3.2: Connection with Maurer's theory (`main.tex:217–227`) -/

/-- For any discrete joint law `(E, X)`, `I(X; X) - I(X; E) = H(X | E)` (`main.tex:224–226`). -/
theorem mutualInfo_self_sub_mutualInfo {α β : Type*} [Finite α] [Finite β]
    (joint : PMF (α × β)) :
    mutualInfo (joint.map fun p ↦ (p.2, p.2)) - mutualInfo (joint.map fun p ↦ (p.2, p.1)) =
      conditionalEntropy joint := by
  rw [mutualInfo_map, mutualInfo_map, conditionalEntropy]
  have hdiag : entropy (joint.map fun p ↦ (p.2, p.2)) = entropy (joint.map Prod.snd) := by
    have hcomp : (joint.map fun p ↦ (p.2, p.2)) = (joint.map Prod.snd).map fun x ↦ (x, x) := by
      rw [PMF.map_comp]; rfl
    rw [hcomp]
    exact entropy_map_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1
  have hswap : entropy (joint.map fun p ↦ (p.2, p.1)) = entropy joint :=
    entropy_map_of_injective joint Prod.swap_injective
  rw [hdiag, hswap]
  ring

/-- For any discrete joint law `(E, X)`, `I(X; X | E) = H(X | E)` (`main.tex:226`). -/
theorem condMutualInfo_self {α β : Type*} [Finite α] [Finite β]
    (joint : PMF (α × β)) :
    condMutualInfo (joint.map fun p ↦ (p.1, p.2, p.2)) = conditionalEntropy joint := by
  rw [condMutualInfo_map, conditionalEntropy]
  have htriple : entropy (joint.map fun p ↦ (p.1, p.2, p.2)) = entropy joint :=
    entropy_map_of_injective joint fun _ _ h ↦
      Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1
  have hpair : (joint.map fun p ↦ (p.1, p.2)) = joint := PMF.map_id joint
  rw [htriple, hpair]
  ring

/-- Maurer's secret-key capacity lower bound `l = I(𝒳_j; 𝒳_j) - I(𝒳_j; ℰ_j)` (`main.tex:219`). -/
noncomputable def maurerLowerBound {j : ℕ} (μ : Fin j → I) : ℝ :=
  mutualInfo ((indepStreamJoint μ).map fun p ↦ (p.2, p.2)) -
    mutualInfo ((indepStreamJoint μ).map fun p ↦ (p.2, p.1))

/-- Maurer's secret-key capacity upper bound `u = I(𝒳_j; 𝒳_j | ℰ_j)` (`main.tex:219`). -/
noncomputable def maurerUpperBound {j : ℕ} (μ : Fin j → I) : ℝ :=
  condMutualInfo ((indepStreamJoint μ).map fun p ↦ (p.1, p.2, p.2))

/-- **Section 3.2 (`main.tex:224–226`)**: Maurer's lower bound decomposes additively across `i`
and equals `∑_{i=1}^j μ_i`. -/
theorem maurerLowerBound_eq_sum_single {j : ℕ} (μ : Fin j → I) :
    maurerLowerBound μ =
      ∑ i, (mutualInfo ((singleBitJoint (μ i)).map fun p ↦ (p.2, p.2)) -
        mutualInfo ((singleBitJoint (μ i)).map fun p ↦ (p.2, p.1))) := by
  rw [maurerLowerBound, mutualInfo_self_sub_mutualInfo, streamEquivocation_eq_sum_single]
  exact Finset.sum_congr rfl fun i _ ↦ (mutualInfo_self_sub_mutualInfo (singleBitJoint (μ i))).symm

/-- **Section 3.2 (`main.tex:224–226`)**: `l = ∑_{i=1}^j μ_i`. -/
theorem maurerLowerBound_eq {j : ℕ} (μ : Fin j → I) :
    maurerLowerBound μ = ∑ i, (μ i : ℝ) := by
  rw [maurerLowerBound, mutualInfo_self_sub_mutualInfo, streamEquivocation_eq_sum]

/-- **Section 3.2 (`main.tex:226`)**: Maurer's upper bound decomposes additively across `i`. -/
theorem maurerUpperBound_eq_sum_single {j : ℕ} (μ : Fin j → I) :
    maurerUpperBound μ =
      ∑ i, condMutualInfo ((singleBitJoint (μ i)).map fun p ↦ (p.1, p.2, p.2)) := by
  rw [maurerUpperBound, condMutualInfo_self, streamEquivocation_eq_sum_single]
  exact Finset.sum_congr rfl fun i _ ↦ (condMutualInfo_self (singleBitJoint (μ i))).symm

/-- **Section 3.2 (`main.tex:226`)**: `u = ∑_{i=1}^j μ_i`. -/
theorem maurerUpperBound_eq {j : ℕ} (μ : Fin j → I) :
    maurerUpperBound μ = ∑ i, (μ i : ℝ) := by
  rw [maurerUpperBound, condMutualInfo_self, streamEquivocation_eq_sum]

/-- **Section 3.2 (`main.tex:219–226`)**: Maurer's lower and upper bounds coincide with the
stream equivocation `H(𝒳_j | ℰ_j) = ∑_{i=1}^j μ_i`. -/
theorem maurer_bounds_eq {j : ℕ} (μ : Fin j → I) :
    maurerLowerBound μ = maurerUpperBound μ ∧
      maurerUpperBound μ = conditionalEntropy (indepStreamJoint μ) ∧
      conditionalEntropy (indepStreamJoint μ) = ∑ i, (μ i : ℝ) :=
  ⟨by rw [maurerLowerBound_eq, maurerUpperBound_eq],
   by rw [maurerUpperBound_eq, streamEquivocation_eq_sum],
   streamEquivocation_eq_sum μ⟩

/-! ### Section 3.3: Connection with Wyner's wiretap channel (`main.tex:229–238`) -/

/-- Joint distribution of `(𝒮_j, (ℰ_j, 𝒳_j))` in the abstract wiretap scheme (`main.tex:234`),
where `𝒮_j` is uniform on `Fin j → Bool` and independent of `(ℰ_j, 𝒳_j)`. -/
noncomputable def wynerAbstractJoint {j : ℕ} (μ : Fin j → I) :
    PMF ((Fin j → Bool) × ((Fin j → Option Bool) × (Fin j → Bool))) :=
  (uniformOfFintype (Fin j → Bool)).bind fun s ↦ (indepStreamJoint μ).map (s, ·)

/-- Achievable secrecy rate `I(𝒮_j; 𝒳_j, 𝒮_j ⊕ 𝒳_j) - I(𝒮_j; ℰ_j, 𝒮_j ⊕ 𝒳_j)` of the abstract
wiretap scheme transmitting `𝒮_j ⊕ 𝒳_j` publicly (`main.tex:234`). -/
noncomputable def wynerAbstractSecrecyRate {j : ℕ} (μ : Fin j → I) : ℝ :=
  mutualInfo ((wynerAbstractJoint μ).map fun t ↦
    (t.1, (t.2.2, fun i ↦ xor (t.1 i) (t.2.2 i)))) -
  mutualInfo ((wynerAbstractJoint μ).map fun t ↦
    (t.1, (t.2.1, fun i ↦ xor (t.1 i) (t.2.2 i))))

/-- **Section 3.3 (`main.tex:234`)**: the abstract wiretap secrecy rate equals the total
equivocation `∑_{i=1}^j μ_i`. -/
theorem wynerAbstractSecrecyRate_eq {j : ℕ} (μ : Fin j → I) :
    wynerAbstractSecrecyRate μ = ∑ i, (μ i : ℝ) := by
  rw [wynerAbstractSecrecyRate, mutualInfo_map, mutualInfo_map]
  -- Term 1: H(X, S ⊕ X) = H(S, X) = H(S, (X, S ⊕ X))
  have h1 :
      entropy ((wynerAbstractJoint μ).map fun t ↦ (t.2.2, fun i ↦ xor (t.1 i) (t.2.2 i))) =
        entropy ((wynerAbstractJoint μ).map fun t ↦
          (t.1, (t.2.2, fun i ↦ xor (t.1 i) (t.2.2 i)))) := by
    let recover : ((Fin j → Bool) × (Fin j → Bool)) →
        ((Fin j → Bool) × ((Fin j → Bool) × (Fin j → Bool))) :=
      fun xm ↦ (fun i ↦ xor (xm.1 i) (xm.2 i), xm)
    have hrec_inj : Function.Injective recover := fun _ _ h ↦ (Prod.mk.inj h).2
    have hcomp :
        ((wynerAbstractJoint μ).map fun t ↦ (t.1, (t.2.2, fun i ↦ xor (t.1 i) (t.2.2 i)))) =
          ((wynerAbstractJoint μ).map fun t ↦
            (t.2.2, fun i ↦ xor (t.1 i) (t.2.2 i))).map recover := by
      rw [PMF.map_comp]
      congr 1; funext ⟨s, e, x⟩
      simp only [Function.comp_apply, recover, Prod.mk.injEq, and_true]
      funext i
      cases s i <;> cases x i <;> rfl
    rw [hcomp, entropy_map_of_injective _ hrec_inj]
  -- Term 2: H(S, (E, S ⊕ X)) = H(S) + H(E, X)
  have h2 :
      entropy ((wynerAbstractJoint μ).map fun t ↦
          (t.1, (t.2.1, fun i ↦ xor (t.1 i) (t.2.2 i)))) =
        entropy (uniformOfFintype (Fin j → Bool)) + entropy (indepStreamJoint μ) := by
    have hinj : Function.Injective
        (fun t : (Fin j → Bool) × ((Fin j → Option Bool) × (Fin j → Bool)) ↦
          (t.1, (t.2.1, fun i ↦ xor (t.1 i) (t.2.2 i)))) := by
      rintro ⟨s₁, e₁, x₁⟩ ⟨s₂, e₂, x₂⟩ h
      have hs : s₁ = s₂ := (Prod.mk.inj h).1
      have he : e₁ = e₂ := (Prod.mk.inj (Prod.mk.inj h).2).1
      have hm : (fun i ↦ xor (s₁ i) (x₁ i)) = fun i ↦ xor (s₂ i) (x₂ i) :=
        (Prod.mk.inj (Prod.mk.inj h).2).2
      subst hs; subst he
      have hx : x₁ = x₂ := by
        funext i
        have hi : xor (s₁ i) (x₁ i) = xor (s₁ i) (x₂ i) := congrFun hm i
        revert hi
        generalize s₁ i = s; generalize x₁ i = a; generalize x₂ i = b
        cases s <;> cases a <;> cases b <;> decide
      subst hx; rfl
    rw [entropy_map_of_injective _ hinj, wynerAbstractJoint, entropy_prod]
  -- Term 3: (E, S ⊕ X) is the independent product of E and uniform M, so H(E, S ⊕ X) = H(E) + H(S)
  have h3 :
      entropy ((wynerAbstractJoint μ).map fun t ↦ (t.2.1, fun i ↦ xor (t.1 i) (t.2.2 i))) =
        entropy ((indepStreamJoint μ).map Prod.fst) +
          entropy (uniformOfFintype (Fin j → Bool)) := by
    have hlaw :
        ((wynerAbstractJoint μ).map fun t ↦ (t.2.1, fun i ↦ xor (t.1 i) (t.2.2 i))) =
          ((indepStreamJoint μ).map Prod.fst).bind fun e ↦
            (uniformOfFintype (Fin j → Bool)).map (e, ·) := by
      rw [wynerAbstractJoint]
      have hcomm :
          (((uniformOfFintype (Fin j → Bool)).bind fun s ↦ (indepStreamJoint μ).map (s, ·)).map
              fun t ↦ (t.2.1, fun i ↦ xor (t.1 i) (t.2.2 i))) =
            (indepStreamJoint μ).bind fun ex ↦
              (uniformOfFintype (Fin j → Bool)).map fun s ↦ (ex.1, fun i ↦ xor (s i) (ex.2 i)) := by
        simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
        rw [PMF.bind_comm]
      rw [hcomm]
      have hshift : ∀ ex : (Fin j → Option Bool) × (Fin j → Bool),
          ((uniformOfFintype (Fin j → Bool)).map fun s ↦ (ex.1, fun i ↦ xor (s i) (ex.2 i))) =
            (uniformOfFintype (Fin j → Bool)).map (ex.1, ·) := by
        intro ⟨e, x⟩
        let eqv : (Fin j → Bool) ≃ (Fin j → Bool) :=
          { toFun := fun s i ↦ xor (s i) (x i)
            invFun := fun m i ↦ xor (m i) (x i)
            left_inv := fun s ↦ by funext i; dsimp only; cases s i <;> cases x i <;> rfl
            right_inv := fun m ↦ by funext i; dsimp only; cases m i <;> cases x i <;> rfl }
        have hcomp :
            ((uniformOfFintype (Fin j → Bool)).map fun s ↦ (e, fun i ↦ xor (s i) (x i))) =
              ((uniformOfFintype (Fin j → Bool)).map eqv).map (e, ·) := by
          rw [PMF.map_comp]; rfl
        rw [hcomp, uniformOfFintype_map_equiv]
      simp_rw [hshift]
      rw [PMF.bind_map]
      rfl
    rw [hlaw, entropy_prod]
  have hcond : conditionalEntropy (indepStreamJoint μ) = ∑ i, (μ i : ℝ) :=
    streamEquivocation_eq_sum μ
  rw [conditionalEntropy] at hcond
  linarith

end Papers.arxiv_2410_02964
