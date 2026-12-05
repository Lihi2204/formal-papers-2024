module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zongbo Bao, Philippe van Dordrecht, Jonas
   Helsen, "Tolerant testing of stabilizer states with a polynomial gap via a generalized
   uncertainty relation", arXiv:2410.21811, https://arxiv.org/abs/2410.21811. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Conditioning
public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.MutualInformation
public import Mathlib.Algebra.Group.Subgroup.Defs

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactness.Compact

/-!
# Entropic Ruzsa Distance, Fibring Identity, and Entropic Balog–Szemerédi–Gowers

This module builds the Shannon-entropy infrastructure on finite elementary abelian `2`-groups
(additive abelian groups satisfying `∀ x, x + x = 0`) needed to prove the entropic Polynomial
Freiman–Ruzsa (PFR) theorem in `PFR.lean`, reusing `CslibFrontier.Probability.Entropy` and
`CslibFrontier.Probability.MutualInformation`.

## Main definitions

* `Papers.arxiv_2410_21811.pmfProd`: independent product of two `PMF`s.
* `Papers.arxiv_2410_21811.pmfConv`: convolution `X + Y` of independent `PMF`s.
* `Papers.arxiv_2410_21811.ruzsaDist`: entropic Ruzsa distance
  `d[X; Y] = H(X + Y) - H(X)/2 - H(Y)/2`.
* `Papers.arxiv_2410_21811.uniformSubgroupPMF`: uniform `PMF` on a subgroup `H ≤ G`.
* `Papers.arxiv_2410_21811.condRuzsaDist`: conditional entropic Ruzsa distance
  `d[A | Z; B | W]`.
* `Papers.arxiv_2410_21811.sharedCondRuzsaDist`: simultaneously conditioned entropic Ruzsa
  distance `d[A | Z; B | Z]`.

## Main results

* `Papers.arxiv_2410_21811.ruzsaDist_comm`, `ruzsaDist_nonneg`, `ruzsaDist_map_add_const`,
  `ruzsaDist_triangle`: basic metric-like properties of `ruzsaDist`.
* `Papers.arxiv_2410_21811.exists_addSubgroup_of_ruzsaDist_eq_zero`: `d[p; q] = 0` iff `p, q`
  are uniform on cosets of a common subgroup `H ≤ G`.
* `Papers.arxiv_2410_21811.condRuzsaDist_sub_le`: conditioning penalty lemma
  `d[A; B | C] - d[A; B] ≤ I(B; C) / 2`.
* `Papers.arxiv_2410_21811.ruzsaDist_conv_sub_le`: sum penalty lemma
  `d[A; B + C] - d[A; B] ≤ (H(B + C) - H(B)) / 2`.
* `Papers.arxiv_2410_21811.fibring_identity`: exact fibring identity for `π (x, y) = x + y`.
* `Papers.arxiv_2410_21811.entropic_bsg`: entropic Balog–Szemerédi–Gowers inequality
  `d[A | A+B; B | A+B] ≤ 3 I(A; B) + 2 H(A+B) - H(A) - H(B)`.
-/

public section

noncomputable section

open scoped Finset ENNReal
open Cslib.Probability.PMF

namespace Papers.arxiv_2410_21811

section PMFProducts

variable {α β γ : Type*}

private theorem mutualInfo_eq [Finite α] [Finite β] (joint : PMF (α × β)) :
    mutualInfo joint =
      entropy (joint.map Prod.fst) + entropy (joint.map Prod.snd) - entropy joint := by
  rw [mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy, conditionalEntropy]
  ring

private theorem entropy_le_add_marginals [Finite α] [Finite β] (joint : PMF (α × β)) :
    entropy joint ≤ entropy (joint.map Prod.fst) + entropy (joint.map Prod.snd) := by
  have h := mutualInfo_nonneg joint
  rw [mutualInfo_eq] at h
  linarith

/-- Independent product distribution of two `PMF`s. -/
@[expose] def pmfProd (p : PMF α) (q : PMF β) : PMF (α × β) :=
  p.bind fun a ↦ q.map (a, ·)

theorem pmfProd_eq_bind (p : PMF α) (q : PMF β) :
    pmfProd p q = p.bind fun a ↦ q.map (a, ·) :=
  rfl

@[simp]
theorem pmfProd_apply (p : PMF α) (q : PMF β) (x : α × β) :
    pmfProd p q x = p x.1 * q x.2 := by
  simpa [pmfProd] using bind_map_prodMk_apply p (fun _ ↦ q) x

@[simp]
theorem pmfProd_map_fst (p : PMF α) (q : PMF β) : (pmfProd p q).map Prod.fst = p := by
  ext a
  rw [map_fst_apply]
  simp only [pmfProd_apply, ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]

@[simp]
theorem pmfProd_map_snd (p : PMF α) (q : PMF β) : (pmfProd p q).map Prod.snd = q := by
  classical
  ext b
  rw [PMF.map_apply, tsum_prod']
  have h2 : ∀ a : α, (∑' b' : β, if b = b' then pmfProd p q (a, b') else 0) = p a * q b :=
    fun a ↦ by
      rw [tsum_eq_single b]
      · simp
      · intro b' hb'; simp [Ne.symm hb']
  simp_rw [h2, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

theorem pmfProd_swap (p : PMF α) (q : PMF β) :
    (pmfProd p q).map Prod.swap = pmfProd q p := by
  classical
  ext ⟨b, a⟩
  rw [PMF.map_apply, tsum_eq_single (a, b)]
  · simp [mul_comm]
  · rintro ⟨a', b'⟩ hx
    have hne : (b, a) ≠ (b', a') := fun h ↦
      hx (Prod.ext (Prod.mk.inj h).2.symm (Prod.mk.inj h).1.symm)
    simp [hne]

theorem entropy_pmfProd [Finite α] [Finite β] (p : PMF α) (q : PMF β) :
    entropy (pmfProd p q) = entropy p + entropy q :=
  entropy_prod p q

/-- Independent convolution `X + Y` of two `PMF`s on an additive monoid. -/
@[expose] def pmfConv {G : Type*} [Add G] (p q : PMF G) : PMF G :=
  (pmfProd p q).map fun xy ↦ xy.1 + xy.2

theorem pmfConv_eq_map_add {G : Type*} [Add G] (p q : PMF G) :
    pmfConv p q = (pmfProd p q).map fun xy ↦ xy.1 + xy.2 :=
  rfl

theorem pmfConv_eq_bind {G : Type*} [Add G] (p q : PMF G) :
    pmfConv p q = p.bind fun a ↦ q.map (a + ·) := by
  simp only [pmfConv, pmfProd, PMF.map_bind, PMF.map_comp]
  rfl

theorem pmfConv_comm {G : Type*} [AddCommSemigroup G] (p q : PMF G) :
    pmfConv p q = pmfConv q p := by
  calc pmfConv p q = ((pmfProd p q).map Prod.swap).map (fun xy ↦ xy.1 + xy.2) := by
        rw [PMF.map_comp]
        exact congrArg (fun f ↦ (pmfProd p q).map f) (funext fun ⟨a, b⟩ ↦ add_comm a b)
    _ = pmfConv q p := by rw [pmfProd_swap]; rfl

theorem pmfConv_assoc {G : Type*} [AddSemigroup G] (p q r : PMF G) :
    pmfConv (pmfConv p q) r = pmfConv p (pmfConv q r) := by
  simp only [pmfConv_eq_bind, PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp]
  refine congrArg (PMF.bind p) (funext fun a ↦ congrArg (PMF.bind q) (funext fun b ↦ ?_))
  exact congrArg (fun f ↦ r.map f) (funext fun c ↦ add_assoc a b c)

theorem pmfConv_map_add_const {G : Type*} [AddCommSemigroup G] (p q : PMF G) (a b : G) :
    pmfConv (p.map (· + a)) (q.map (· + b)) = (pmfConv p q).map (· + (a + b)) := by
  simp only [pmfConv_eq_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp]
  refine congrArg (PMF.bind p) (funext fun x ↦ ?_)
  exact congrArg (fun f ↦ q.map f) (funext fun y ↦ by simp only [Function.comp_apply]; ac_rfl)

/-- Entropic Ruzsa distance `d[p; q] = H(X + Y) - H(X)/2 - H(Y)/2` in bits. -/
@[expose] def ruzsaDist {G : Type*} [Finite G] [Add G] (p q : PMF G) : ℝ :=
  entropy (pmfConv p q) - entropy p / 2 - entropy q / 2

theorem ruzsaDist_eq_sub {G : Type*} [Finite G] [Add G] (p q : PMF G) :
    ruzsaDist p q = entropy (pmfConv p q) - entropy p / 2 - entropy q / 2 :=
  rfl

/-- Conditional entropic Ruzsa distance `d[Y₁ | Z₁; Y₂ | Z₂]` for two joint laws
`ν₁ : PMF (α × G)` and `ν₂ : PMF (β × G)`. -/
@[expose] def condRuzsaDist {α β G : Type*} [Fintype α] [Fintype β] [Finite G] [Add G]
    (ν₁ : PMF (α × G)) (ν₂ : PMF (β × G)) : ℝ :=
  ∑ a : α, ∑ b : β, ((ν₁.map Prod.fst) a).toReal * ((ν₂.map Prod.fst) b).toReal *
    ruzsaDist (conditionalSnd ν₁ a) (conditionalSnd ν₂ b)

theorem condRuzsaDist_eq_sum {α β G : Type*} [Fintype α] [Fintype β] [Finite G] [Add G]
    (ν₁ : PMF (α × G)) (ν₂ : PMF (β × G)) :
    condRuzsaDist ν₁ ν₂ =
      ∑ a : α, ∑ b : β, ((ν₁.map Prod.fst) a).toReal * ((ν₂.map Prod.fst) b).toReal *
        ruzsaDist (conditionalSnd ν₁ a) (conditionalSnd ν₂ b) :=
  rfl

/-- Simultaneously conditioned entropic Ruzsa distance `d[A | Z; B | Z]` for a joint law
`ν : PMF (γ × G × G)` where the conditioning variable `Z` is shared. -/
@[expose] def sharedCondRuzsaDist {γ G : Type*} [Fintype γ] [Finite G] [Add G]
    (ν : PMF (γ × G × G)) : ℝ :=
  ∑ c : γ, ((ν.map Prod.fst) c).toReal *
    ruzsaDist ((conditionalSnd ν c).map Prod.fst) ((conditionalSnd ν c).map Prod.snd)

theorem sharedCondRuzsaDist_eq_sum {γ G : Type*} [Fintype γ] [Finite G] [Add G]
    (ν : PMF (γ × G × G)) :
    sharedCondRuzsaDist ν =
      ∑ c : γ, ((ν.map Prod.fst) c).toReal *
        ruzsaDist ((conditionalSnd ν c).map Prod.fst) ((conditionalSnd ν c).map Prod.snd) :=
  rfl

/-- Uniform `PMF` on a subgroup `H ≤ G` (as a `PMF G`). -/
def uniformSubgroupPMF {G : Type*} [Finite G] [AddCommGroup G] (H : AddSubgroup G) : PMF G :=
  let _ : Fintype H := Fintype.ofFinite H
  let _ : Nonempty H := ⟨⟨0, H.zero_mem⟩⟩
  (uniformOfFintype H).map Subtype.val

end PMFProducts

section ElementaryAbelian2

variable {G : Type*} [Finite G] [AddCommGroup G]

/-- Submodularity of Shannon entropy: `H(C, A, B) + H(C) ≤ H(C, A) + H(C, B)`. -/
theorem entropy_submodularity {Ω α β γ : Type*} [Finite α] [Finite β] [Finite γ]
    (ν : PMF Ω) (C : Ω → γ) (A : Ω → α) (B : Ω → β) :
    entropy (ν.map fun ω ↦ (C ω, A ω, B ω)) + entropy (ν.map C) ≤
      entropy (ν.map fun ω ↦ (C ω, A ω)) + entropy (ν.map fun ω ↦ (C ω, B ω)) := by
  have h := condMutualInfo_nonneg (ν.map fun ω ↦ (C ω, A ω, B ω))
  rw [condMutualInfo_map] at h
  linarith

theorem ruzsaDist_comm (p q : PMF G) : ruzsaDist p q = ruzsaDist q p := by
  simp only [ruzsaDist, pmfConv_comm p q]; ring

theorem entropy_le_entropy_pmfConv_left (p q : PMF G) :
    entropy p ≤ entropy (pmfConv p q) := by
  have h1 : conditionalEntropy ((pmfProd p q).map fun xy ↦ (xy.2, xy.1 + xy.2)) ≤
      entropy (pmfConv p q) := by
    have hmi := mutualInfo_nonneg ((pmfProd p q).map fun xy ↦ (xy.2, xy.1 + xy.2))
    rw [mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy, PMF.map_comp] at hmi
    have hsnd : (pmfProd p q).map (Prod.snd ∘ fun xy : G × G ↦ (xy.2, xy.1 + xy.2)) =
        pmfConv p q := rfl
    rw [hsnd] at hmi
    linarith
  have h2 : conditionalEntropy ((pmfProd p q).map fun xy ↦ (xy.2, xy.1 + xy.2)) = entropy p := by
    rw [conditionalEntropy, PMF.map_comp]
    have hfst : (pmfProd p q).map (Prod.fst ∘ fun xy : G × G ↦ (xy.2, xy.1 + xy.2)) = q := by
      simp [Function.comp_def]
    have hinj : Function.Injective (fun xy : G × G ↦ (xy.2, xy.1 + xy.2)) := by
      rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (add_right_cancel (h.1 ▸ h.2)) h.1
    rw [hfst, entropy_map_of_injective _ hinj, entropy_pmfProd]
    ring
  linarith

theorem entropy_le_entropy_pmfConv_right (p q : PMF G) :
    entropy q ≤ entropy (pmfConv p q) := by
  rw [pmfConv_comm]; exact entropy_le_entropy_pmfConv_left q p

theorem ruzsaDist_nonneg (p q : PMF G) : 0 ≤ ruzsaDist p q := by
  rw [ruzsaDist]
  linarith [entropy_le_entropy_pmfConv_left p q, entropy_le_entropy_pmfConv_right p q]

theorem ruzsaDist_map_add_const (p q : PMF G) (a b : G) :
    ruzsaDist (p.map (· + a)) (q.map (· + b)) = ruzsaDist p q := by
  simp only [ruzsaDist, pmfConv_map_add_const]
  rw [entropy_map_of_injective _ (add_left_injective (a + b)),
    entropy_map_of_injective _ (add_left_injective a),
    entropy_map_of_injective _ (add_left_injective b)]

private theorem triple_submodularity_aux (h2 : ∀ x : G, x + x = 0) (p q r : PMF G) :
    entropy (pmfConv p (pmfConv q r)) + entropy p + entropy q + entropy r ≤
      (entropy p + entropy (pmfConv q r)) + (entropy r + entropy (pmfConv p q)) := by
  let ν : PMF (G × G × G) := pmfProd p (pmfProd q r)
  have hsub := entropy_submodularity ν
    (fun t ↦ t.1 + t.2.1 + t.2.2) (fun t ↦ t.1) (fun t ↦ t.2.2)
  have hABC : entropy (ν.map fun t ↦ (t.1 + t.2.1 + t.2.2, t.1, t.2.2)) =
      entropy p + entropy q + entropy r := by
    have hinj : Function.Injective (fun t : G × G × G ↦ (t.1 + t.2.1 + t.2.2, t.1, t.2.2)) := by
      rintro ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩ h
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨hsum, rfl, rfl⟩
      have hy : y₁ = y₂ := by
        have := congrArg (fun u ↦ x₁ + u + z₁) hsum
        simpa [add_assoc, add_left_comm, h2] using this
      rw [hy]
    rw [entropy_map_of_injective _ hinj, entropy_pmfProd, entropy_pmfProd]
    ring
  have hAC : entropy (ν.map fun t ↦ (t.1 + t.2.1 + t.2.2, t.1)) =
      entropy p + entropy (pmfConv q r) := by
    have hmap : (ν.map fun t ↦ (t.1 + t.2.1 + t.2.2, t.1)) =
        (pmfProd p (pmfConv q r)).map fun ab ↦ (ab.1 + ab.2, ab.1) := by
      simp only [ν, pmfProd, pmfConv_eq_bind, PMF.map_bind, PMF.map_comp]
      refine congrArg (PMF.bind p) (funext fun x ↦ congrArg (PMF.bind q) (funext fun y ↦ ?_))
      exact congrArg (fun f ↦ r.map f) (funext fun z ↦ by
        simp only [Function.comp_apply, add_assoc])
    have hinj : Function.Injective (fun ab : G × G ↦ (ab.1 + ab.2, ab.1)) := by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 (add_left_cancel (h.2 ▸ h.1))
    rw [hmap, entropy_map_of_injective _ hinj, entropy_pmfProd]
  have hBC : entropy (ν.map fun t ↦ (t.1 + t.2.1 + t.2.2, t.2.2)) =
      entropy r + entropy (pmfConv p q) := by
    have hmap : (ν.map fun t ↦ (t.1 + t.2.1 + t.2.2, t.2.2)) =
        (pmfProd (pmfConv p q) r).map fun ab ↦ (ab.1 + ab.2, ab.2) := by
      simp only [ν, pmfProd, pmfConv_eq_bind, PMF.map_bind, PMF.bind_bind, PMF.bind_map,
        PMF.map_comp, Function.comp_apply]
      rfl
    have hinj : Function.Injective (fun ab : G × G ↦ (ab.1 + ab.2, ab.2)) := by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (add_right_cancel (h.2 ▸ h.1)) h.2
    rw [hmap, entropy_map_of_injective _ hinj, entropy_pmfProd, add_comm]
  have hC : ν.map (fun t ↦ t.1 + t.2.1 + t.2.2) = pmfConv p (pmfConv q r) := by
    simp only [ν, pmfProd, pmfConv_eq_bind, PMF.map_bind, PMF.map_comp]
    refine congrArg (PMF.bind p) (funext fun x ↦ congrArg (PMF.bind q) (funext fun y ↦ ?_))
    exact congrArg (fun f ↦ r.map f) (funext fun z ↦ by
      simp only [Function.comp_apply, add_assoc])
  rw [hABC, hAC, hBC, hC] at hsub
  linarith

/-- **Entropic Ruzsa triangle inequality** in an elementary abelian `2`-group:
`d[p; r] ≤ d[p; q] + d[q; r]`. -/
theorem ruzsaDist_triangle (h2 : ∀ x : G, x + x = 0) (p q r : PMF G) :
    ruzsaDist p r ≤ ruzsaDist p q + ruzsaDist q r := by
  have hsub := triple_submodularity_aux h2 p q r
  have hC : entropy (pmfConv p r) ≤ entropy (pmfConv p (pmfConv q r)) := by
    have heq : pmfConv p (pmfConv q r) = pmfConv (pmfConv p r) q := by
      rw [pmfConv_comm q r, ← pmfConv_assoc]
    rw [heq]
    exact entropy_le_entropy_pmfConv_left (pmfConv p r) q
  simp only [ruzsaDist]
  linarith

/-- **Lemma B (Sum penalty)**: `d[p; q + r] - d[p; q] ≤ (H(q + r) - H(q)) / 2`. -/
theorem ruzsaDist_conv_sub_le (h2 : ∀ x : G, x + x = 0) (p q r : PMF G) :
    ruzsaDist p (pmfConv q r) - ruzsaDist p q ≤ (entropy (pmfConv q r) - entropy q) / 2 := by
  have hsub := triple_submodularity_aux h2 p q r
  simp only [ruzsaDist]
  linarith

/-- **Lemma A (Conditioning penalty)**: for `p : PMF G` and a joint law `ν : PMF (α × G)`,
`d[p; B | A] - d[p; B] ≤ I(A; B) / 2`. -/
theorem condRuzsaDist_sub_le {α : Type*} [Fintype α] (p : PMF G) (ν : PMF (α × G)) :
    (∑ a : α, ((ν.map Prod.fst) a).toReal * ruzsaDist p (conditionalSnd ν a)) -
        ruzsaDist p (ν.map Prod.snd) ≤ mutualInfo ν / 2 := by
  have hsum1 : (∑ a : α, ((ν.map Prod.fst) a).toReal) = 1 := sum_toReal (ν.map Prod.fst)
  let joint : PMF (α × G) :=
    (ν.map Prod.fst).bind fun a ↦ (pmfConv p (conditionalSnd ν a)).map (a, ·)
  have hjoint_snd : joint.map Prod.snd = pmfConv p (ν.map Prod.snd) := by
    have hrec := bind_conditionalSnd ν
    have hsnd_eq : ν.map Prod.snd = (ν.map Prod.fst).bind (conditionalSnd ν) := by
      conv_lhs => rw [← hrec]
      simp only [PMF.map_bind, PMF.map_comp]
      refine congrArg (PMF.bind (ν.map Prod.fst)) (funext fun a ↦ ?_)
      exact PMF.map_id (conditionalSnd ν a)
    rw [hsnd_eq]
    simp only [joint, pmfConv_eq_bind, PMF.map_bind, PMF.map_comp]
    rw [PMF.bind_comm]
    rfl
  have hce_sum : (∑ a : α, ((ν.map Prod.fst) a).toReal * entropy (pmfConv p (conditionalSnd ν a))) =
      conditionalEntropy joint :=
    (conditionalEntropy_bind_pair (ν.map Prod.fst) (fun a ↦ pmfConv p (conditionalSnd ν a))).symm
  have hce_le : conditionalEntropy joint ≤ entropy (pmfConv p (ν.map Prod.snd)) := by
    have hmi := mutualInfo_nonneg joint
    rw [mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy, hjoint_snd] at hmi
    linarith
  have hce_ν : (∑ a : α, ((ν.map Prod.fst) a).toReal * entropy (conditionalSnd ν a)) =
      conditionalEntropy ν := (conditionalEntropy_eq_sum ν).symm
  have hexp : (∑ a : α, ((ν.map Prod.fst) a).toReal * ruzsaDist p (conditionalSnd ν a)) =
      conditionalEntropy joint - entropy p / 2 - conditionalEntropy ν / 2 := by
    simp only [ruzsaDist, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1, one_mul,
      hce_sum]
    have hdiv : (∑ a : α, ((ν.map Prod.fst) a).toReal * (entropy (conditionalSnd ν a) / 2)) =
        conditionalEntropy ν / 2 := by
      rw [← hce_ν, Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ ↦ by ring
    rw [hdiv]
  rw [hexp, ruzsaDist, mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy]
  linarith

/-- Uniform subgroup `PMF` has entropy `log₂ |H|`. -/
theorem entropy_uniformSubgroupPMF (H : AddSubgroup G) :
    entropy (uniformSubgroupPMF H) = Real.logb 2 (Nat.card H) := by
  let _ : Fintype H := Fintype.ofFinite H
  have : Nonempty H := ⟨⟨0, H.zero_mem⟩⟩
  have hinj : Function.Injective (Subtype.val : H → G) := Subtype.val_injective
  simp only [uniformSubgroupPMF]
  rw [entropy_map_of_injective _ hinj, entropy_uniform, Nat.card_eq_fintype_card]

theorem uniformSubgroupPMF_apply (H : AddSubgroup G) (x : G) [Decidable (x ∈ H)] :
    uniformSubgroupPMF H x = if x ∈ H then (Nat.card H : ℝ≥0∞)⁻¹ else 0 := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  have : Nonempty H := ⟨⟨0, H.zero_mem⟩⟩
  simp only [uniformSubgroupPMF, PMF.map_apply, uniformOfFintype_apply,
    Nat.card_eq_fintype_card]
  by_cases hx : x ∈ H
  · simp only [hx, ↓reduceIte]
    rw [tsum_eq_single (⟨x, hx⟩ : H)]
    · simp
    · intro y hy
      have hne : x ≠ y.1 := fun h ↦ hy (Subtype.ext h.symm)
      simp [hne]
  · simp only [hx, ↓reduceIte]
    refine tsum_eq_zero_iff.mpr fun y ↦ ?_
    have hne : x ≠ y.1 := fun h ↦ hx (h ▸ y.2)
    simp [hne]

/-- **Zero Ruzsa distance characterization**: if `d[p; q] = 0` in an elementary abelian `2`-group,
then there exists a subgroup `H ≤ G` and shifts `a, b ∈ G` such that `p` is uniform on `a + H`
and `q` is uniform on `b + H`. -/
theorem exists_addSubgroup_of_ruzsaDist_eq_zero (h2 : ∀ x : G, x + x = 0)
    {p q : PMF G} (h0 : ruzsaDist p q = 0) :
    ∃ (H : AddSubgroup G) (a b : G),
      p = (uniformSubgroupPMF H).map (· + a) ∧ q = (uniformSubgroupPMF H).map (· + b) := by
  classical
  let : Fintype G := Fintype.ofFinite G
  -- Step 1: Any distribution with `d[r; r] = 0` is uniform on a coset of its period subgroup.
  have hself : ∀ r : PMF G, ruzsaDist r r = 0 →
      ∃ (H : AddSubgroup G) (a : G), r = (uniformSubgroupPMF H).map (· + a) := by
    intro r hr0
    have hent : entropy (pmfConv r r) = entropy r := by
      simp only [ruzsaDist] at hr0; linarith
    let joint : PMF (G × G) := (pmfProd r r).map fun xy ↦ (xy.2, xy.1 + xy.2)
    have hfst : joint.map Prod.fst = r := by
      rw [PMF.map_comp]; exact pmfProd_map_snd r r
    have hsnd : joint.map Prod.snd = pmfConv r r := by
      rw [PMF.map_comp]; rfl
    have hinj : Function.Injective (fun xy : G × G ↦ (xy.2, xy.1 + xy.2)) := by
      rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (add_right_cancel (h.1 ▸ h.2)) h.1
    have hmi : mutualInfo joint = 0 := by
      rw [mutualInfo_eq, hfst, hsnd, entropy_map_of_injective _ hinj, entropy_pmfProd, hent]; ring
    have hindep := (mutualInfo_eq_zero_iff joint).mp hmi
    rw [hfst, hsnd] at hindep
    have hshift : ∀ y ∈ r.support, ∀ z : G, r (z + y) = pmfConv r r z := by
      intro y hy z
      have heq := congrArg (fun μ : PMF (G × G) ↦ μ (y, z)) hindep
      have hlhs : joint (y, z) = r (z + y) * r y := by
        simp only [joint, PMF.map_apply]
        rw [tsum_eq_single (z + y, y)]
        · have hz : z + y + y = z := by rw [add_assoc, h2, add_zero]
          simp [hz]
        · rintro ⟨a, b⟩ hab
          have hne : (y, z) ≠ (b, a + b) := by
            intro h
            simp only [Prod.mk.injEq] at h
            rcases h with ⟨hby, hz⟩
            subst hby
            have ha : a = z + y := by
              have := congrArg (· + y) hz
              simpa [add_assoc, h2] using this.symm
            exact hab (Prod.ext ha rfl)
          simp [hne]
      have hrhs : (r.bind fun a ↦ (pmfConv r r).map (a, ·)) (y, z) = r y * pmfConv r r z :=
        pmfProd_apply r (pmfConv r r) (y, z)
      rw [hlhs, hrhs, mul_comm (r (z + y))] at heq
      exact (ENNReal.mul_right_inj hy (PMF.apply_ne_top r y)).mp heq
    let H : AddSubgroup G :=
      { carrier := {h : G | ∀ z : G, r (z + h) = r z}
        add_mem' := fun {h₁ h₂} hh₁ hh₂ z ↦ by rw [← add_assoc, hh₂, hh₁]
        zero_mem' := fun z ↦ by simp
        neg_mem' := fun {h} hh z ↦ by
          have hneg : -h = h := neg_eq_iff_add_eq_zero.mpr (h2 h)
          rw [hneg]; exact hh z }
    obtain ⟨y₀, hy₀⟩ := r.support_nonempty
    have hmem_H : ∀ y ∈ r.support, y + y₀ ∈ H := by
      intro y hy z
      have h1 := hshift y hy (z + y₀)
      have h2' := hshift y₀ hy₀ (z + y₀)
      have h3 : z + y₀ + y₀ = z := by rw [add_assoc, h2, add_zero]
      rw [h3] at h2'
      calc r (z + (y + y₀)) = r (z + y₀ + y) := by congr 1; abel
        _ = pmfConv r r (z + y₀) := h1
        _ = r z := h2'.symm
    have hconst : ∀ x : G, r x = if x + y₀ ∈ H then r y₀ else 0 := by
      intro x
      by_cases hx : x + y₀ ∈ H
      · simp only [hx, ↓reduceIte]
        have h1 := hx y₀
        have h2' : y₀ + (x + y₀) = x := by
          rw [add_comm x y₀, ← add_assoc, h2, zero_add]
        rwa [h2'] at h1
      · simp only [hx, ↓reduceIte]
        by_contra hne
        exact hx (hmem_H x hne)
    have hcard_eq : (Nat.card H : ℝ≥0∞) * r y₀ = 1 := by
      have hts := PMF.tsum_coe r
      rw [tsum_fintype] at hts
      have hsum_eq : (∑ x : G, r x) = ∑ x : G, if x + y₀ ∈ H then r y₀ else 0 :=
        Finset.sum_congr rfl fun x _ ↦ hconst x
      rw [hsum_eq] at hts
      have hbij : (∑ x : G, if x + y₀ ∈ H then r y₀ else 0) =
          ∑ _h : H, r y₀ := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun x hx ↦ (⟨x + y₀, (Finset.mem_filter.mp hx).2⟩ : H))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ add_right_cancel (congrArg Subtype.val h))
          (fun h _ ↦ ⟨h.1 + y₀, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by rw [add_assoc, h2, add_zero]; exact h.2⟩,
            Subtype.ext (show h.1 + y₀ + y₀ = h.1 by rw [add_assoc, h2, add_zero])⟩)
          (fun _ _ ↦ rfl)
      rw [hbij, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Nat.card_eq_fintype_card] at hts
      exact hts
    have hr_val : r y₀ = (Nat.card H : ℝ≥0∞)⁻¹ := by
      have : Nonempty H := ⟨⟨0, H.zero_mem⟩⟩
      have hcard_pos : 0 < Nat.card H := Nat.card_pos
      have hne0 : (Nat.card H : ℝ≥0∞) ≠ 0 := by exact_mod_cast hcard_pos.ne'
      have hnetop : (Nat.card H : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      have := congrArg ((Nat.card H : ℝ≥0∞)⁻¹ * ·) hcard_eq
      rwa [← mul_assoc, ENNReal.inv_mul_cancel hne0 hnetop, one_mul, mul_one] at this
    refine ⟨H, y₀, ?_⟩
    ext x
    rw [hconst x, hr_val, PMF.map_apply]
    rw [tsum_eq_single (x + y₀)]
    · have hx' : x + y₀ + y₀ = x := by rw [add_assoc, h2, add_zero]
      rw [hx', uniformSubgroupPMF_apply]
      simp
    · intro y hy
      have hne : x ≠ y + y₀ := by
        intro h
        have := congrArg (· + y₀) h
        simp only [add_assoc, h2, add_zero] at this
        exact hy this.symm
      simp [hne]
  -- Step 2: Apply Step 1 to both `p` and `q`, then equate their subgroups.
  have hp0 : ruzsaDist p p = 0 :=
    le_antisymm (by have := ruzsaDist_triangle h2 p q p; rw [ruzsaDist_comm q p] at this; linarith)
      (ruzsaDist_nonneg p p)
  have hq0 : ruzsaDist q q = 0 :=
    le_antisymm (by have := ruzsaDist_triangle h2 q p q; rw [ruzsaDist_comm q p] at this; linarith)
      (ruzsaDist_nonneg q q)
  obtain ⟨H₁, a, rfl⟩ := hself p hp0
  obtain ⟨H₂, b, rfl⟩ := hself q hq0
  rw [ruzsaDist_map_add_const] at h0
  have hH_eq : H₁ = H₂ := by
    have he1 : entropy (pmfConv (uniformSubgroupPMF H₁) (uniformSubgroupPMF H₂)) =
        entropy (uniformSubgroupPMF H₁) := by
      have hle1 := entropy_le_entropy_pmfConv_left (uniformSubgroupPMF H₁) (uniformSubgroupPMF H₂)
      have hle2 := entropy_le_entropy_pmfConv_right (uniformSubgroupPMF H₁) (uniformSubgroupPMF H₂)
      simp only [ruzsaDist] at h0
      linarith
    have he2 : entropy (pmfConv (uniformSubgroupPMF H₁) (uniformSubgroupPMF H₂)) =
        entropy (uniformSubgroupPMF H₂) := by
      have hle1 := entropy_le_entropy_pmfConv_left (uniformSubgroupPMF H₁) (uniformSubgroupPMF H₂)
      have hle2 := entropy_le_entropy_pmfConv_right (uniformSubgroupPMF H₁) (uniformSubgroupPMF H₂)
      simp only [ruzsaDist] at h0
      linarith
    have hcard_eq : Nat.card H₁ = Nat.card H₂ := by
      have hlog : Real.logb 2 (Nat.card H₁) = Real.logb 2 (Nat.card H₂) := by
        rw [← entropy_uniformSubgroupPMF, ← entropy_uniformSubgroupPMF, ← he1, he2]
      have : Nonempty H₁ := ⟨⟨0, H₁.zero_mem⟩⟩
      have : Nonempty H₂ := ⟨⟨0, H₂.zero_mem⟩⟩
      have h1pos : (0 : ℝ) < Nat.card H₁ := by exact_mod_cast (Nat.card_pos (α := H₁))
      have h2pos : (0 : ℝ) < Nat.card H₂ := by exact_mod_cast (Nat.card_pos (α := H₂))
      have hreal : (Nat.card H₁ : ℝ) = (Nat.card H₂ : ℝ) := by
        have := congrArg (fun t : ℝ ↦ (2 : ℝ) ^ t) hlog
        rwa [Real.rpow_logb zero_lt_two (by norm_num) h1pos,
          Real.rpow_logb zero_lt_two (by norm_num) h2pos] at this
      exact_mod_cast hreal
    let joint : PMF (G × G) :=
      (pmfProd (uniformSubgroupPMF H₁) (uniformSubgroupPMF H₂)).map fun xy ↦ (xy.2, xy.1 + xy.2)
    have hfst : joint.map Prod.fst = uniformSubgroupPMF H₂ := by
      rw [PMF.map_comp]; exact pmfProd_map_snd _ _
    have hsnd : joint.map Prod.snd = pmfConv (uniformSubgroupPMF H₁) (uniformSubgroupPMF H₂) := by
      rw [PMF.map_comp]; rfl
    have hinj : Function.Injective (fun xy : G × G ↦ (xy.2, xy.1 + xy.2)) := by
      rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (add_right_cancel (h.1 ▸ h.2)) h.1
    have hmi : mutualInfo joint = 0 := by
      rw [mutualInfo_eq, hfst, hsnd, entropy_map_of_injective _ hinj, entropy_pmfProd, he1]; ring
    have hindep := (mutualInfo_eq_zero_iff joint).mp hmi
    rw [hfst, hsnd] at hindep
    have hle : H₂ ≤ H₁ := by
      intro y hy
      have hy_supp : uniformSubgroupPMF H₂ y ≠ 0 := by
        rw [uniformSubgroupPMF_apply]
        simp only [hy, ↓reduceIte]
        exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
      have h0_supp : uniformSubgroupPMF H₂ 0 ≠ 0 := by
        rw [uniformSubgroupPMF_apply]
        simp only [H₂.zero_mem, ↓reduceIte]
        exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
      have heval : ∀ u : G, uniformSubgroupPMF H₂ u ≠ 0 →
          uniformSubgroupPMF H₁ u =
            pmfConv (uniformSubgroupPMF H₁) (uniformSubgroupPMF H₂) 0 := by
        intro u hu
        have heq := congrArg (fun μ : PMF (G × G) ↦ μ (u, 0)) hindep
        have hlhs : joint (u, 0) = uniformSubgroupPMF H₁ u * uniformSubgroupPMF H₂ u := by
          simp only [joint, PMF.map_apply]
          rw [tsum_eq_single (u, u)]
          · simp [h2]
          · rintro ⟨a', b'⟩ hab
            have hne : (u, 0) ≠ (b', a' + b') := by
              intro h
              simp only [Prod.mk.injEq] at h
              rcases h with ⟨hbu, hz⟩
              subst hbu
              have ha' : a' = u := by
                have := congrArg (· + u) hz
                simpa [add_assoc, h2] using this.symm
              exact hab (Prod.ext ha' rfl)
            simp [hne]
        have hrhs : (uniformSubgroupPMF H₂ |>.bind fun a ↦
            (pmfConv (uniformSubgroupPMF H₁) (uniformSubgroupPMF H₂)).map (a, ·)) (u, 0) =
            uniformSubgroupPMF H₂ u *
              pmfConv (uniformSubgroupPMF H₁) (uniformSubgroupPMF H₂) 0 :=
          pmfProd_apply _ _ (u, 0)
        rw [hlhs, hrhs, mul_comm (uniformSubgroupPMF H₁ u)] at heq
        exact (ENNReal.mul_right_inj hu (PMF.apply_ne_top _ u)).mp heq
      have h1eq := (heval y hy_supp).trans (heval 0 h0_supp).symm
      rw [uniformSubgroupPMF_apply H₁ y, uniformSubgroupPMF_apply H₁ 0] at h1eq
      simp only [H₁.zero_mem, ↓reduceIte] at h1eq
      by_contra hnot
      simp only [hnot, ↓reduceIte] at h1eq
      exact (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)) h1eq.symm
    have hcard_fin : Fintype.card H₁ = Fintype.card H₂ := by
      simpa only [Nat.card_eq_fintype_card] using hcard_eq
    have hsub : (H₂ : Set G) ⊆ (H₁ : Set G) := hle
    have hfin_eq : (H₂ : Set G).toFinset = (H₁ : Set G).toFinset := by
      refine Finset.eq_of_subset_of_card_le (Set.toFinset_subset_toFinset.mpr hsub) ?_
      simp [Set.toFinset_card, hcard_fin]
    ext x
    have := Finset.ext_iff.mp hfin_eq x
    simpa using this.symm
  rw [hH_eq]
  exact ⟨H₂, a, b, rfl, rfl⟩

end ElementaryAbelian2

section FibringAndBSG

variable {G : Type*} [Fintype G] [AddCommGroup G]

/-- **Lemma C (Fibring identity)** for independent `p₁, p₂ : PMF (G × G)` and `π (x, y) = x + y`:
`d[p₁; p₂] = d[π(p₁); π(p₂)] + d[p₁ | π(p₁); p₂ | π(p₂)] + I(Z₁+Z₂; (π(Z₁), π(Z₂)) | π(Z₁+Z₂))`. -/
theorem fibring_identity (p₁ p₂ : PMF (G × G)) :
    let π : G × G → G := fun x ↦ x.1 + x.2
    let ν : PMF ((G × G) × (G × G)) := pmfProd p₁ p₂
    ruzsaDist p₁ p₂ =
      ruzsaDist (p₁.map π) (p₂.map π) +
        condRuzsaDist (p₁.map fun x ↦ (π x, x)) (p₂.map fun x ↦ (π x, x)) +
        condMutualInfo (ν.map fun z ↦ (π (z.1 + z.2), z.1 + z.2, (π z.1, π z.2))) := by
  classical
  intro π ν
  have hsum_one : ∀ q : PMF G, (∑ a : G, (q a).toReal) = 1 := fun q ↦ sum_toReal q
  let c₁ : G → PMF (G × G) := conditionalSnd (p₁.map fun x ↦ (π x, x))
  let c₂ : G → PMF (G × G) := conditionalSnd (p₂.map fun x ↦ (π x, x))
  have hfst₁ : (p₁.map fun x ↦ (π x, x)).map Prod.fst = p₁.map π := by rw [PMF.map_comp]; rfl
  have hfst₂ : (p₂.map fun x ↦ (π x, x)).map Prod.fst = p₂.map π := by rw [PMF.map_comp]; rfl
  have hce₁ : (∑ a : G, ((p₁.map π) a).toReal * entropy (c₁ a)) =
      entropy p₁ - entropy (p₁.map π) := by
    have h := conditionalEntropy_eq_sum (p₁.map fun x ↦ (π x, x))
    rw [hfst₁] at h
    rw [← h, conditionalEntropy, hfst₁, entropy_map_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
  have hce₂ : (∑ b : G, ((p₂.map π) b).toReal * entropy (c₂ b)) =
      entropy p₂ - entropy (p₂.map π) := by
    have h := conditionalEntropy_eq_sum (p₂.map fun x ↦ (π x, x))
    rw [hfst₂] at h
    rw [← h, conditionalEntropy, hfst₂, entropy_map_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
  have hconv_law : (ν.map fun z ↦ ((π z.1, π z.2), z.1 + z.2)) =
      (pmfProd (p₁.map π) (p₂.map π)).bind fun ab ↦
        (pmfConv (c₁ ab.1) (c₂ ab.2)).map (ab, ·) := by
    ext ⟨⟨a, b⟩, w⟩
    rw [bind_map_prodMk_apply (pmfProd (p₁.map π) (p₂.map π))
      (fun ab ↦ pmfConv (c₁ ab.1) (c₂ ab.2)) ((a, b), w), pmfProd_apply]
    dsimp only
    have hre₁ : ∀ x : G × G, (p₁.map π) a * c₁ a x = if a = π x then p₁ x else 0 := fun x ↦ by
      have hm := marginal_mul_conditionalSnd (p₁.map fun y ↦ (π y, y)) a x
      rw [hfst₁] at hm
      rw [hm, PMF.map_apply, tsum_eq_single x]
      · simp
      · intro y hy; simp [Ne.symm hy]
    have hre₂ : ∀ y : G × G, (p₂.map π) b * c₂ b y = if b = π y then p₂ y else 0 := fun y ↦ by
      have hm := marginal_mul_conditionalSnd (p₂.map fun x ↦ (π x, x)) b y
      rw [hfst₂] at hm
      rw [hm, PMF.map_apply, tsum_eq_single y]
      · simp
      · intro x hx; simp [Ne.symm hx]
    conv_lhs => rw [PMF.map_apply, tsum_prod']
    conv_rhs => arg 2; rw [pmfConv, PMF.map_apply, tsum_prod']
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun x ↦ ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun y ↦ ?_
    simp only [ν, pmfProd_apply, mul_ite, mul_zero]
    by_cases hxy : w = x + y
    · simp only [hxy, ↓reduceIte, Prod.mk.injEq, and_true]
      calc (if a = π x ∧ b = π y then p₁ x * p₂ y else 0)
          = (if a = π x then p₁ x else 0) * (if b = π y then p₂ y else 0) := by
              by_cases ha : a = π x <;> by_cases hb : b = π y <;> simp [ha, hb]
        _ = ((p₁.map π) a * c₁ a x) * ((p₂.map π) b * c₂ b y) := by rw [hre₁ x, hre₂ y]
        _ = (p₁.map π) a * (p₂.map π) b * (c₁ a x * c₂ b y) := by ring
    · simp [hxy]
  have hconv_sum : (∑ a : G, ∑ b : G, ((p₁.map π) a).toReal * ((p₂.map π) b).toReal *
      entropy (pmfConv (c₁ a) (c₂ b))) =
      entropy (ν.map fun z ↦ ((π z.1, π z.2), z.1 + z.2)) -
        entropy (p₁.map π) - entropy (p₂.map π) := by
    have hbp := entropy_bind_pair (pmfProd (p₁.map π) (p₂.map π))
      (fun ab : G × G ↦ pmfConv (c₁ ab.1) (c₂ ab.2))
    rw [← hconv_law, entropy_pmfProd, Fintype.sum_prod_type] at hbp
    have hmul : (∑ a : G, ∑ b : G, (pmfProd (p₁.map π) (p₂.map π) (a, b)).toReal *
        entropy (pmfConv (c₁ a) (c₂ b))) =
        ∑ a : G, ∑ b : G, ((p₁.map π) a).toReal * ((p₂.map π) b).toReal *
          entropy (pmfConv (c₁ a) (c₂ b)) := by
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [pmfProd_apply, ENNReal.toReal_mul]
    rw [hmul] at hbp
    linarith
  have hcond_expand : condRuzsaDist (p₁.map fun x ↦ (π x, x)) (p₂.map fun x ↦ (π x, x)) =
      entropy (ν.map fun z ↦ ((π z.1, π z.2), z.1 + z.2)) -
        entropy (p₁.map π) / 2 - entropy (p₂.map π) / 2 - entropy p₁ / 2 - entropy p₂ / 2 := by
    simp only [condRuzsaDist, hfst₁, hfst₂, ruzsaDist, mul_sub, Finset.sum_sub_distrib]
    rw [hconv_sum]
    have h1 : (∑ a : G, ∑ b : G, ((p₁.map π) a).toReal * ((p₂.map π) b).toReal *
        (entropy (c₁ a) / 2)) = (entropy p₁ - entropy (p₁.map π)) / 2 := by
      calc ∑ a : G, ∑ b : G, ((p₁.map π) a).toReal * ((p₂.map π) b).toReal *
            (entropy (c₁ a) / 2)
          = (∑ a : G, ((p₁.map π) a).toReal * entropy (c₁ a)) *
              (∑ b : G, ((p₂.map π) b).toReal) / 2 := by
            rw [Finset.sum_mul, Finset.sum_div]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_div]
            refine Finset.sum_congr rfl fun b _ ↦ by ring
        _ = (entropy p₁ - entropy (p₁.map π)) / 2 := by rw [hce₁, hsum_one, mul_one]
    have h2 : (∑ a : G, ∑ b : G, ((p₁.map π) a).toReal * ((p₂.map π) b).toReal *
        (entropy (c₂ b) / 2)) = (entropy p₂ - entropy (p₂.map π)) / 2 := by
      calc ∑ a : G, ∑ b : G, ((p₁.map π) a).toReal * ((p₂.map π) b).toReal *
            (entropy (c₂ b) / 2)
          = (∑ a : G, ((p₁.map π) a).toReal) *
              (∑ b : G, ((p₂.map π) b).toReal * entropy (c₂ b)) / 2 := by
            rw [Finset.sum_mul, Finset.sum_div]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_div]
            refine Finset.sum_congr rfl fun b _ ↦ by ring
        _ = (entropy p₂ - entropy (p₂.map π)) / 2 := by rw [hce₂, hsum_one, one_mul]
    rw [h1, h2]; ring
  have hcmi : condMutualInfo (ν.map fun z ↦ (π (z.1 + z.2), z.1 + z.2, (π z.1, π z.2))) =
      entropy (pmfConv p₁ p₂) + entropy (p₁.map π) + entropy (p₂.map π) -
        entropy (ν.map fun z ↦ ((π z.1, π z.2), z.1 + z.2)) -
        entropy (pmfConv (p₁.map π) (p₂.map π)) := by
    rw [condMutualInfo_map]
    have hCA : entropy (ν.map fun z ↦ (π (z.1 + z.2), z.1 + z.2)) = entropy (pmfConv p₁ p₂) := by
      have hinj : Function.Injective (fun w : G × G ↦ (π w, w)) := fun _ _ h ↦ (Prod.mk.inj h).2
      exact entropy_map_eq_of_comp ν (F := fun z ↦ z.1 + z.2) hinj (fun _ _ ↦ rfl)
    have hCB : entropy (ν.map fun z ↦ (π (z.1 + z.2), (π z.1, π z.2))) =
        entropy (p₁.map π) + entropy (p₂.map π) := by
      have hπ_add : ∀ z : (G × G) × (G × G), π (z.1 + z.2) = π z.1 + π z.2 := fun z ↦ by
        simp only [π, Prod.fst_add, Prod.snd_add]; abel
      have hinj : Function.Injective (fun ab : G × G ↦ (ab.1 + ab.2, ab)) :=
        fun _ _ h ↦ (Prod.mk.inj h).2
      have hmap : (ν.map fun z ↦ (π z.1, π z.2)) = pmfProd (p₁.map π) (p₂.map π) := by
        simp only [ν, pmfProd, PMF.map_bind, PMF.bind_map, PMF.map_comp]
        rfl
      calc entropy (ν.map fun z ↦ (π (z.1 + z.2), (π z.1, π z.2)))
          = entropy (ν.map fun z ↦ (π z.1, π z.2)) :=
            entropy_map_eq_of_comp ν (F := fun z ↦ (π z.1, π z.2)) hinj (fun z _ ↦ by
              simp [hπ_add])
        _ = entropy (p₁.map π) + entropy (p₂.map π) := by rw [hmap, entropy_pmfProd]
    have hCAB : entropy (ν.map fun z ↦ (π (z.1 + z.2), z.1 + z.2, (π z.1, π z.2))) =
        entropy (ν.map fun z ↦ ((π z.1, π z.2), z.1 + z.2)) := by
      have hinj : Function.Injective (fun t : (G × G) × (G × G) ↦ (π t.2, t.2, t.1)) := by
        rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.2.2 h.2.1
      exact entropy_map_eq_of_comp ν (F := fun z ↦ ((π z.1, π z.2), z.1 + z.2)) hinj
        (fun _ _ ↦ rfl)
    have hC : ν.map (fun z ↦ π (z.1 + z.2)) = pmfConv (p₁.map π) (p₂.map π) := by
      simp only [ν, pmfConv_eq_bind, pmfProd, PMF.map_bind, PMF.bind_map, PMF.map_comp]
      refine congrArg (PMF.bind p₁) (funext fun x ↦ ?_)
      exact congrArg (fun f ↦ p₂.map f) (funext fun y ↦ by
        simp only [Function.comp_apply, π, Prod.fst_add, Prod.snd_add]; abel)
    rw [hCA, hCB, hCAB, hC]
    ring
  rw [hcond_expand, hcmi]
  simp only [ruzsaDist]
  ring

/-- **Lemma D (Entropic Balog–Szemerédi–Gowers inequality)**:
for any joint distribution `ν : PMF (G × G)` on an elementary abelian `2`-group (writing `S = A+B`),
`d[A | S; B | S] ≤ 3 I(A; B) + 2 H(S) - H(A) - H(B)`. -/
theorem entropic_bsg (h2 : ∀ x : G, x + x = 0) (ν : PMF (G × G)) :
    let S : G × G → G := fun ab ↦ ab.1 + ab.2
    sharedCondRuzsaDist (ν.map fun ab ↦ (S ab, ab)) ≤
      3 * mutualInfo ν + 2 * entropy (ν.map S) -
        entropy (ν.map Prod.fst) - entropy (ν.map Prod.snd) := by
  intro S
  let νS : PMF (G × G × G) := ν.map fun ab ↦ (S ab, ab)
  have hνS_fst : νS.map Prod.fst = ν.map S := by rw [PMF.map_comp]; rfl
  let c : G → PMF (G × G) := conditionalSnd νS
  let μ : PMF (G × (G × G) × (G × G)) :=
    (ν.map S).bind fun s ↦ (pmfProd (c s) (c s)).map (s, ·)
  have hmarg1 : (μ.map fun t ↦ t.2.1) = ν := by
    have hrec := bind_conditionalSnd νS
    rw [hνS_fst] at hrec
    have h1 : (μ.map fun t ↦ (t.1, t.2.1)) = νS := by
      rw [← hrec]
      simp only [μ, PMF.map_bind, PMF.map_comp]
      refine congrArg (PMF.bind (ν.map S)) (funext fun s ↦ ?_)
      calc (pmfProd (c s) (c s)).map ((fun t : G × (G × G) × (G × G) ↦ (t.1, t.2.1)) ∘ (s, ·))
          = ((pmfProd (c s) (c s)).map Prod.fst).map (s, ·) := by rw [PMF.map_comp]; rfl
        _ = (c s).map (s, ·) := by rw [pmfProd_map_fst]
    have h2' : νS.map Prod.snd = ν := by rw [PMF.map_comp]; exact PMF.map_id ν
    rw [← h2', ← h1, PMF.map_comp]; rfl
  have hmarg2 : (μ.map fun t ↦ t.2.2) = ν := by
    have hswap : μ.map (fun t ↦ (t.1, t.2.2, t.2.1)) = μ := by
      simp only [μ, PMF.map_bind, PMF.map_comp]
      refine congrArg (PMF.bind (ν.map S)) (funext fun s ↦ ?_)
      calc (pmfProd (c s) (c s)).map
              ((fun t : G × (G × G) × (G × G) ↦ (t.1, t.2.2, t.2.1)) ∘ (s, ·))
          = ((pmfProd (c s) (c s)).map Prod.swap).map (s, ·) := by rw [PMF.map_comp]; rfl
        _ = (pmfProd (c s) (c s)).map (s, ·) := by rw [pmfProd_swap]
    calc (μ.map fun t ↦ t.2.2) = (μ.map fun t ↦ (t.1, t.2.2, t.2.1)).map (fun t ↦ t.2.1) := by
          rw [PMF.map_comp]; rfl
      _ = ν := by rw [hswap, hmarg1]
  have hsupp : ∀ t ∈ μ.support, t.2.1.1 + t.2.1.2 = t.1 ∧ t.2.2.1 + t.2.2.2 = t.1 := by
    rintro ⟨s, ab₁, ab₂⟩ ht
    rw [PMF.mem_support_bind_iff] at ht
    obtain ⟨s', hs', hmap⟩ := ht
    rw [PMF.mem_support_map_iff] at hmap
    obtain ⟨⟨p₁, p₂⟩, hp, heq⟩ := hmap
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, rfl⟩
    have h1 : p₁ ∈ (c s').support := by
      rw [PMF.mem_support_iff] at hp ⊢
      rw [pmfProd_apply] at hp
      exact left_ne_zero_of_mul hp
    have h2' : p₂ ∈ (c s').support := by
      rw [PMF.mem_support_iff] at hp ⊢
      rw [pmfProd_apply] at hp
      exact right_ne_zero_of_mul hp
    have hs'_ne : (ν.map S) s' ≠ 0 := (PMF.mem_support_iff _ _).mp hs'
    exact ⟨eq_of_mem_support_conditionalSnd_map ν S hs'_ne h1,
      eq_of_mem_support_conditionalSnd_map ν S hs'_ne h2'⟩
  let U : G × (G × G) × (G × G) → G := fun t ↦ t.2.1.1 + t.2.2.2
  have hsub := entropy_submodularity μ U (fun t ↦ (t.2.1.1, t.2.2.2)) (fun t ↦ (t.2.2.1, t.2.1.2))
  have hU_eq : ∀ t ∈ μ.support, t.2.2.1 + t.2.1.2 = U t := by
    intro t ht
    obtain ⟨h1, h2'⟩ := hsupp t ht
    calc t.2.2.1 + t.2.1.2
        = t.2.2.1 + t.2.1.2 + ((t.2.1.1 + t.2.1.2) + (t.2.2.1 + t.2.2.2)) := by
            rw [h1, h2', h2, add_zero]
      _ = (t.2.2.1 + t.2.2.1) + (t.2.1.2 + t.2.1.2) + (t.2.1.1 + t.2.2.2) := by abel
      _ = U t := by simp [U, h2]
  have hUA : entropy (μ.map fun t ↦ (U t, (t.2.1.1, t.2.2.2))) =
      entropy (μ.map fun t ↦ (t.2.1.1, t.2.2.2)) :=
    entropy_map_eq_of_comp μ (F := fun t ↦ (t.2.1.1, t.2.2.2))
      (e := fun p : G × G ↦ (p.1 + p.2, p)) (fun _ _ h ↦ (Prod.mk.inj h).2) (fun _ _ ↦ rfl)
  have hUB : entropy (μ.map fun t ↦ (U t, (t.2.2.1, t.2.1.2))) =
      entropy (μ.map fun t ↦ (t.2.2.1, t.2.1.2)) :=
    entropy_map_eq_of_comp μ (F := fun t ↦ (t.2.2.1, t.2.1.2))
      (e := fun p : G × G ↦ (p.1 + p.2, p)) (fun _ _ h ↦ (Prod.mk.inj h).2)
      (fun t ht ↦ by simp [hU_eq t ht])
  have hUAB :
      entropy (μ.map fun t ↦ (U t, (t.2.1.1, t.2.2.2), (t.2.2.1, t.2.1.2))) = entropy μ := by
    refine entropy_map_of_injOn μ ?_
    rintro ⟨s₁, ⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ h₁ ⟨s₂, ⟨a₁', b₁'⟩, ⟨a₂', b₂'⟩⟩ h₂ hf
    simp only [U, Prod.mk.injEq] at hf
    rcases hf with ⟨_, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    have hs1 := (hsupp _ h₁).1
    have hs2 := (hsupp _ h₂).1
    exact Prod.ext (hs1.symm.trans hs2) rfl
  have hμ_ent : entropy μ = 2 * entropy ν - entropy (ν.map S) := by
    have hbp := entropy_bind_pair (ν.map S) (fun s ↦ pmfProd (c s) (c s))
    have hsum_c : (∑ s : G, ((ν.map S) s).toReal * entropy (pmfProd (c s) (c s))) =
        2 * (entropy ν - entropy (ν.map S)) := by
      simp_rw [entropy_pmfProd, ← two_mul, ← mul_assoc, mul_comm _ (2 : ℝ), mul_assoc,
        ← Finset.mul_sum]
      have hce := conditionalEntropy_eq_sum νS
      rw [hνS_fst] at hce
      rw [← hce, conditionalEntropy, hνS_fst,
        entropy_map_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
    rw [show μ = (ν.map S).bind fun s ↦ (pmfProd (c s) (c s)).map (s, ·) from rfl,
      hbp, hsum_c]
    ring
  have hA₁B₂ : entropy (μ.map fun t ↦ (t.2.1.1, t.2.2.2)) ≤
      entropy (ν.map Prod.fst) + entropy (ν.map Prod.snd) := by
    have h1 := entropy_le_add_marginals (μ.map fun t ↦ (t.2.1.1, t.2.2.2))
    have hf1 : (μ.map fun t ↦ (t.2.1.1, t.2.2.2)).map Prod.fst = ν.map Prod.fst := by
      rw [← hmarg1, PMF.map_comp, PMF.map_comp]; rfl
    have hf2 : (μ.map fun t ↦ (t.2.1.1, t.2.2.2)).map Prod.snd = ν.map Prod.snd := by
      rw [← hmarg2, PMF.map_comp, PMF.map_comp]; rfl
    rwa [hf1, hf2] at h1
  have hA₂B₁ : entropy (μ.map fun t ↦ (t.2.2.1, t.2.1.2)) ≤
      entropy (ν.map Prod.fst) + entropy (ν.map Prod.snd) := by
    have h1 := entropy_le_add_marginals (μ.map fun t ↦ (t.2.2.1, t.2.1.2))
    have hf1 : (μ.map fun t ↦ (t.2.2.1, t.2.1.2)).map Prod.fst = ν.map Prod.fst := by
      rw [← hmarg2, PMF.map_comp, PMF.map_comp]; rfl
    have hf2 : (μ.map fun t ↦ (t.2.2.1, t.2.1.2)).map Prod.snd = ν.map Prod.snd := by
      rw [← hmarg1, PMF.map_comp, PMF.map_comp]; rfl
    rwa [hf1, hf2] at h1
  rw [hUAB, hUA, hUB, hμ_ent] at hsub
  have hU_cond_le : (∑ s : G, ((ν.map S) s).toReal *
      entropy (pmfConv ((c s).map Prod.fst) ((c s).map Prod.snd))) ≤ entropy (μ.map U) := by
    let μU : PMF (G × G) := (ν.map S).bind fun s ↦
      (pmfConv ((c s).map Prod.fst) ((c s).map Prod.snd)).map (s, ·)
    have hce := conditionalEntropy_bind_pair (ν.map S)
      (fun s ↦ pmfConv ((c s).map Prod.fst) ((c s).map Prod.snd))
    have hsnd : μU.map Prod.snd = μ.map U := by
      simp only [μU, μ, pmfConv_eq_bind, pmfProd, PMF.map_bind, PMF.map_comp]
      refine congrArg (PMF.bind (ν.map S)) (funext fun s ↦ ?_)
      simp only [PMF.bind_map]; rfl
    have hmi := mutualInfo_nonneg μU
    rw [mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy, hsnd] at hmi
    rw [← hce]
    linarith
  have hAB_cond : ∀ s ∈ (ν.map S).support,
      entropy ((c s).map Prod.fst) = entropy (c s) ∧
        entropy ((c s).map Prod.snd) = entropy (c s) := by
    intro s hs
    have hsupp_s : ∀ ab ∈ (c s).support, ab.1 + ab.2 = s :=
      fun ab hab ↦ eq_of_mem_support_conditionalSnd_map ν S hs hab
    constructor
    · refine entropy_map_of_injOn (c s) ?_
      rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 h
      dsimp only at h; subst h
      have h1' := hsupp_s _ h1; have h2' := hsupp_s _ h2
      have hb : b₁ = b₂ := add_left_cancel (h1'.trans h2'.symm)
      rw [hb]
    · refine entropy_map_of_injOn (c s) ?_
      rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 h
      dsimp only at h; subst h
      have h1' := hsupp_s _ h1; have h2' := hsupp_s _ h2
      have ha : a₁ = a₂ := add_right_cancel (h1'.trans h2'.symm)
      rw [ha]
  have hce_c : (∑ s : G, ((ν.map S) s).toReal * entropy (c s)) =
      entropy ν - entropy (ν.map S) := by
    have hce := conditionalEntropy_eq_sum νS
    rw [hνS_fst] at hce
    rw [← hce, conditionalEntropy, hνS_fst,
      entropy_map_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
  have hshared_eq : sharedCondRuzsaDist νS =
      (∑ s : G, ((ν.map S) s).toReal *
        entropy (pmfConv ((c s).map Prod.fst) ((c s).map Prod.snd))) -
        (entropy ν - entropy (ν.map S)) := by
    simp only [sharedCondRuzsaDist, hνS_fst, ruzsaDist]
    change (∑ s : G, ((ν.map S) s).toReal *
      (entropy (pmfConv ((c s).map Prod.fst) ((c s).map Prod.snd)) -
        entropy ((c s).map Prod.fst) / 2 - entropy ((c s).map Prod.snd) / 2)) = _
    have hterm : ∀ s : G, ((ν.map S) s).toReal *
        (entropy (pmfConv ((c s).map Prod.fst) ((c s).map Prod.snd)) -
          entropy ((c s).map Prod.fst) / 2 - entropy ((c s).map Prod.snd) / 2) =
        ((ν.map S) s).toReal * entropy (pmfConv ((c s).map Prod.fst) ((c s).map Prod.snd)) -
          ((ν.map S) s).toReal * entropy (c s) := fun s ↦ by
      by_cases hs : (ν.map S) s = 0
      · simp [hs]
      · obtain ⟨h1, h2'⟩ := hAB_cond s hs
        rw [h1, h2']; ring
    simp_rw [hterm, Finset.sum_sub_distrib, hce_c]
  rw [show (ν.map fun ab ↦ (S ab, ab)) = νS from rfl, hshared_eq, mutualInfo_eq]
  linarith

end FibringAndBSG

section TauExistence

private theorem continuous_finset_sum_real {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have h1 : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have h2 : Continuous (fun x ↦ ∑ i ∈ s, f i x) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have h3 : Continuous (fun x ↦ f a x + ∑ i ∈ s, f i x) :=
      continuous_add.comp (h1.prodMk h2)
    simpa [Finset.sum_insert ha] using h3

private def realSimplex (G : Type*) [Fintype G] : Set (G → ℝ) :=
  {f : G → ℝ | (∀ x : G, 0 ≤ f x) ∧ (∑ x : G, f x) = 1}

private theorem isCompact_realSimplex {G : Type*} [Fintype G] : IsCompact (realSimplex G) := by
  have hsub : realSimplex G ⊆ Set.pi Set.univ (fun _ : G ↦ Set.Icc (0 : ℝ) 1) := by
    rintro f ⟨hnn, hsum⟩ x _
    refine ⟨hnn x, ?_⟩
    rw [← hsum]
    exact Finset.single_le_sum (fun y _ ↦ hnn y) (Finset.mem_univ x)
  have hclosed : IsClosed (realSimplex G) := by
    have h1 : IsClosed {f : G → ℝ | ∀ x : G, 0 ≤ f x} := by
      have heq : {f : G → ℝ | ∀ x : G, 0 ≤ f x} = ⋂ x : G, {f : G → ℝ | 0 ≤ f x} := by
        ext f; simp
      rw [heq]
      exact isClosed_iInter fun x ↦ isClosed_le continuous_const (continuous_apply x)
    have h2 : IsClosed {f : G → ℝ | (∑ x : G, f x) = 1} :=
      isClosed_eq (continuous_finset_sum_real _ _ fun x _ ↦ continuous_apply x) continuous_const
    exact h1.inter h2
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hclosed hsub

private def simplexToPMF {G : Type*} [Fintype G] (f : G → ℝ) (hf : f ∈ realSimplex G) : PMF G :=
  ⟨fun x ↦ ENNReal.ofReal (f x), by
    simpa [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hf.1 x), hf.2] using
      hasSum_fintype (fun x : G ↦ ENNReal.ofReal (f x))⟩

private theorem simplexToPMF_toReal {G : Type*} [Fintype G] (f : G → ℝ) (hf : f ∈ realSimplex G)
    (x : G) : (simplexToPMF f hf x).toReal = f x :=
  ENNReal.toReal_ofReal (hf.1 x)

private theorem pmf_to_simplex {G : Type*} [Fintype G] (p : PMF G) :
    (fun x ↦ (p x).toReal) ∈ realSimplex G :=
  ⟨fun _ ↦ ENNReal.toReal_nonneg, sum_toReal p⟩

private theorem pmfConv_apply_toReal {G : Type*} [Fintype G] [AddCommGroup G]
    (p q : PMF G) (z : G) :
    (pmfConv p q z).toReal = ∑ x : G, (p x).toReal * (q (z - x)).toReal := by
  classical
  have h1 : pmfConv p q z = ∑ x : G, p x * q (z - x) := by
    rw [pmfConv, PMF.map_apply, tsum_prod', tsum_fintype]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [tsum_eq_single (z - x)]
    · simp [add_sub_cancel]
    · intro y hy
      have hne : z ≠ x + y := fun h ↦ hy (by
        have := congrArg (· - x) h
        simpa [add_comm, add_sub_cancel_right] using this.symm)
      simp [hne]
  rw [h1, ENNReal.toReal_sum (fun x _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top p x)
    (PMF.apply_ne_top q (z - x)))]
  refine Finset.sum_congr rfl fun x _ ↦ ENNReal.toReal_mul

private theorem ruzsaDist_eq_real_formula {G : Type*} [Fintype G] [AddCommGroup G]
    (p q : PMF G) :
    ruzsaDist p q =
      (∑ z : G, Real.negMulLog (∑ x : G, (p x).toReal * (q (z - x)).toReal)) / Real.log 2 -
      (∑ x : G, Real.negMulLog (p x).toReal) / Real.log 2 / 2 -
      (∑ y : G, Real.negMulLog (q y).toReal) / Real.log 2 / 2 := by
  simp only [ruzsaDist, entropy_eq_sum, pmfConv_apply_toReal]

/-- Existence of a minimizer `(p₁, p₂)` of the PFR `τ`-functional
`d[p₁; p₂] + η d[p₀; p₁] + η d[q₀; p₂]` on a finite abelian group by compactness of the simplex. -/
theorem exists_tau_minimizer {G : Type*} [Finite G] [AddCommGroup G]
    (p₀ q₀ : PMF G) (η : ℝ) :
    ∃ p₁ p₂ : PMF G, ∀ q₁ q₂ : PMF G,
      ruzsaDist p₁ p₂ + η * ruzsaDist p₀ p₁ + η * ruzsaDist q₀ p₂ ≤
        ruzsaDist q₁ q₂ + η * ruzsaDist p₀ q₁ + η * ruzsaDist q₀ q₂ := by
  let _ : Fintype G := Fintype.ofFinite G
  let H : (G → ℝ) → ℝ := fun f ↦ (∑ x : G, Real.negMulLog (f x)) / Real.log 2
  let D : (G → ℝ) × (G → ℝ) → ℝ := fun fg ↦
    H (fun z ↦ ∑ x : G, fg.1 x * fg.2 (z - x)) - H fg.1 / 2 - H fg.2 / 2
  let f₀ : G → ℝ := fun x ↦ (p₀ x).toReal
  let g₀ : G → ℝ := fun x ↦ (q₀ x).toReal
  let τ : (G → ℝ) × (G → ℝ) → ℝ := fun fg ↦
    D fg + η * D (f₀, fg.1) + η * D (g₀, fg.2)
  have hH_cont : Continuous H :=
    (continuous_finset_sum_real _ _ fun x _ ↦
      Real.continuous_negMulLog.comp (continuous_apply x)).div_const _
  have hconv_cont : Continuous (fun fg : (G → ℝ) × (G → ℝ) ↦
      fun z : G ↦ ∑ x : G, fg.1 x * fg.2 (z - x)) :=
    continuous_pi fun z ↦ continuous_finset_sum_real _ _ fun x _ ↦
      ((continuous_apply x).comp continuous_fst).mul
        ((continuous_apply (z - x)).comp continuous_snd)
  have hD_cont : Continuous D :=
    ((hH_cont.comp hconv_cont).sub ((hH_cont.comp continuous_fst).div_const 2)).sub
      ((hH_cont.comp continuous_snd).div_const 2)
  have hτ_cont : Continuous τ :=
    (hD_cont.add (continuous_const.mul (hD_cont.comp (continuous_const.prodMk continuous_fst)))).add
      (continuous_const.mul (hD_cont.comp (continuous_const.prodMk continuous_snd)))
  have hK_comp : IsCompact (realSimplex G ×ˢ realSimplex G) :=
    isCompact_realSimplex.prod isCompact_realSimplex
  have hK_ne : (realSimplex G ×ˢ realSimplex G).Nonempty :=
    ⟨(f₀, g₀), pmf_to_simplex p₀, pmf_to_simplex q₀⟩
  obtain ⟨⟨f₁, f₂⟩, ⟨hf₁, hf₂⟩, hmin⟩ := hK_comp.exists_isMinOn hK_ne hτ_cont.continuousOn
  have hD_eq : ∀ p q : PMF G, D (fun x ↦ (p x).toReal, fun x ↦ (q x).toReal) = ruzsaDist p q :=
    fun p q ↦ (ruzsaDist_eq_real_formula p q).symm
  refine ⟨simplexToPMF f₁ hf₁, simplexToPMF f₂ hf₂, fun q₁ q₂ ↦ ?_⟩
  have hle : τ (f₁, f₂) ≤ τ (fun x ↦ (q₁ x).toReal, fun x ↦ (q₂ x).toReal) :=
    hmin (show (fun x ↦ (q₁ x).toReal, fun x ↦ (q₂ x).toReal) ∈
      realSimplex G ×ˢ realSimplex G from ⟨pmf_to_simplex q₁, pmf_to_simplex q₂⟩)
  have hf₁_eq : (fun x ↦ (simplexToPMF f₁ hf₁ x).toReal) = f₁ :=
    funext (simplexToPMF_toReal f₁ hf₁)
  have hf₂_eq : (fun x ↦ (simplexToPMF f₂ hf₂ x).toReal) = f₂ :=
    funext (simplexToPMF_toReal f₂ hf₂)
  dsimp only [τ] at hle
  rw [← hf₁_eq, ← hf₂_eq] at hle
  simpa only [f₀, g₀, hD_eq] using hle

end TauExistence

end Papers.arxiv_2410_21811
