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

public import Papers.arxiv_2410_21811.EntropicRuzsa

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal

/-!
# Entropic Polynomial Freiman–Ruzsa Theorem on Finite Elementary Abelian `2`-Groups

This module proves the entropic Polynomial Freiman–Ruzsa (PFR) theorem with constant `10`
(Gowers–Green–Manners–Tao 2023/2024) on finite elementary abelian `2`-groups: for any
distributions `p₀, q₀` on `G`, there exists a subgroup `H ≤ G` with
`d[p₀; U_H] + d[q₀; U_H] ≤ 10 d[p₀; q₀]`.

## Main results

* `Papers.arxiv_2410_21811.entropic_pfr`: for any `p₀ q₀ : PMF G` on a finite elementary
  abelian `2`-group, there exists a subgroup `H ≤ G` with
  `d[p₀; U_H] + d[q₀; U_H] ≤ 10 d[p₀; q₀]`.
-/

public section

noncomputable section

open scoped Finset ENNReal Pointwise
open Cslib.Probability.PMF

namespace Papers.arxiv_2410_21811

section EntropicPFR

/-- If `p, q : PMF (G × G)` have constant coordinate sums `x.1 + x.2 = u` and `y.1 + y.2 = u'`
on their supports, then `d[p; q] = d[p.map Prod.fst; q.map Prod.fst]`. -/
private theorem ruzsaDist_prod_eq_fst_of_sum_const {G : Type*} [Finite G] [AddCommGroup G]
    {p q : PMF (G × G)} {u u' : G}
    (hp : ∀ x ∈ p.support, x.1 + x.2 = u) (hq : ∀ y ∈ q.support, y.1 + y.2 = u') :
    ruzsaDist p q = ruzsaDist (p.map Prod.fst) (q.map Prod.fst) := by
  have hp_inj : Set.InjOn Prod.fst p.support := by
    rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 ha
    dsimp only at ha; subst ha
    have hb : b₁ = b₂ := add_left_cancel ((hp _ h1).trans (hp _ h2).symm)
    rw [hb]
  have hq_inj : Set.InjOn Prod.fst q.support := by
    rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 ha
    dsimp only at ha; subst ha
    have hb : b₁ = b₂ := add_left_cancel ((hq _ h1).trans (hq _ h2).symm)
    rw [hb]
  have hpq_inj : Set.InjOn Prod.fst (pmfConv p q).support := by
    have hsupp : ∀ z ∈ (pmfConv p q).support, z.1 + z.2 = u + u' := by
      intro z hz
      rw [pmfConv_eq_map_add, PMF.mem_support_map_iff] at hz
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := hz
      rw [PMF.mem_support_iff, pmfProd_apply] at hxy
      have hx : x ∈ p.support := left_ne_zero_of_mul hxy
      have hy : y ∈ q.support := right_ne_zero_of_mul hxy
      calc (x + y).1 + (x + y).2 = (x.1 + x.2) + (y.1 + y.2) := by
            simp only [Prod.fst_add, Prod.snd_add]; abel
        _ = u + u' := by rw [hp x hx, hq y hy]
    rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 ha
    dsimp only at ha; subst ha
    have hb : b₁ = b₂ := add_left_cancel ((hsupp _ h1).trans (hsupp _ h2).symm)
    rw [hb]
  have hconv_fst : (pmfConv p q).map Prod.fst = pmfConv (p.map Prod.fst) (q.map Prod.fst) := by
    simp only [pmfConv_eq_bind, PMF.map_bind, PMF.bind_map, PMF.map_comp]
    rfl
  rw [ruzsaDist_eq_sub, ruzsaDist_eq_sub, ← hconv_fst,
    entropy_map_of_injOn _ hpq_inj, entropy_map_of_injOn _ hp_inj, entropy_map_of_injOn _ hq_inj]

private theorem ennreal_tsum_div_right {ι : Type*} (f : ι → ENNReal) (c : ENNReal) :
    (∑' i, f i) / c = ∑' i, f i / c := by
  simp only [div_eq_mul_inv, ENNReal.tsum_mul_right]

/-- Conditioning on the first coordinate commutes with mapping the second coordinate. -/
private theorem conditionalSnd_map_snd_comm {α β γ : Type*}
    (ν : PMF (α × β)) (f : β → γ) {a : α} (ha : (ν.map Prod.fst) a ≠ 0) :
    (conditionalSnd ν a).map f = conditionalSnd (ν.map fun ab ↦ (ab.1, f ab.2)) a := by
  classical
  ext c
  have hfst : (ν.map fun ab ↦ (ab.1, f ab.2)).map Prod.fst = ν.map Prod.fst := by
    rw [PMF.map_comp]; rfl
  have hp1 : a ∈ (ν.map Prod.fst).support := (PMF.mem_support_iff _ _).mpr ha
  have hp2 : a ∈ ((ν.map fun ab ↦ (ab.1, f ab.2)).map Prod.fst).support := by
    rw [hfst]; exact hp1
  rw [PMF.map_apply, conditionalSnd_apply _ _ hp2, hfst]
  have hite : ∀ b : β, (if c = f b then conditionalSnd ν a b else 0) =
      (if c = f b then ν (a, b) else 0) / (ν.map Prod.fst) a := fun b ↦ by
    by_cases h : c = f b <;> simp [h, conditionalSnd_apply _ _ hp1]
  simp_rw [hite, ← ennreal_tsum_div_right]
  congr 1
  symm
  rw [PMF.map_apply, tsum_prod', tsum_eq_single a]
  · refine tsum_congr fun b ↦ by simp
  · intro a' ha'; refine tsum_eq_zero_iff.mpr fun _ ↦ by simp [Ne.symm ha']

/-- Product of Ruzsa distances: `d[p₁ × p₂; q₁ × q₂] = d[p₁; q₁] + d[p₂; q₂]`. -/
private theorem ruzsaDist_pmfProd {G : Type*} [Finite G] [AddCommGroup G]
    (p₁ p₂ q₁ q₂ : PMF G) :
    ruzsaDist (pmfProd p₁ p₂) (pmfProd q₁ q₂) = ruzsaDist p₁ q₁ + ruzsaDist p₂ q₂ := by
  have hconv : pmfConv (pmfProd p₁ p₂) (pmfProd q₁ q₂) =
      pmfProd (pmfConv p₁ q₁) (pmfConv p₂ q₂) := by
    simp only [pmfConv_eq_bind, pmfProd_eq_bind, PMF.map_bind, PMF.bind_bind, PMF.bind_map,
      PMF.map_comp, Function.comp_def]
    refine congrArg (PMF.bind p₁) (funext fun a ↦ ?_)
    rw [PMF.bind_comm p₂ q₁]
    rfl
  simp only [ruzsaDist_eq_sub, hconv, entropy_pmfProd]
  ring

private theorem mutualInfo_eq_sub_entropies {α β : Type*} [Finite α] [Finite β]
    (joint : PMF (α × β)) :
    mutualInfo joint =
      entropy (joint.map Prod.fst) + entropy (joint.map Prod.snd) - entropy joint := by
  rw [mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy, conditionalEntropy]; ring

private theorem condMutualInfo_symm_aux {Ω α β γ : Type*} [Finite α] [Finite β] [Finite γ]
    (ν : PMF Ω) (C : Ω → γ) (A : Ω → α) (B : Ω → β) :
    condMutualInfo (ν.map fun ω ↦ (C ω, A ω, B ω)) =
      condMutualInfo (ν.map fun ω ↦ (C ω, B ω, A ω)) := by
  rw [condMutualInfo_map, condMutualInfo_map]
  have hswap : entropy (ν.map fun ω ↦ (C ω, A ω, B ω)) =
      entropy (ν.map fun ω ↦ (C ω, B ω, A ω)) :=
    entropy_map_eq_of_comp ν (F := fun ω ↦ (C ω, B ω, A ω))
      (e := fun t : γ × β × α ↦ (t.1, t.2.2, t.2.1))
      (fun ⟨c₁, b₁, a₁⟩ ⟨c₂, b₂, a₂⟩ h ↦ by
        simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (Prod.ext h.2.2 h.2.1))
      (fun _ _ ↦ rfl)
  rw [hswap]; ring

/-- Second penalty upper bound for the 4-copy coupling `(X₁, X₂, X₁', X₂')` in Entropic PFR:
conditioning on `(S, W') ↔ (W, W')` decomposes `U | (W=w, W'=w')` into an independent convolution
and `V | (W=w, W'=w')` into its translate by `w'`. -/
private theorem tau_min_p_bound2 {G : Type*} [Fintype G] [AddCommGroup G]
    (h2 : ∀ x : G, x + x = 0) (p₀ q₀ p₁ p₂ : PMF G) :
    let μ : PMF ((G × G) × (G × G)) := pmfProd (pmfProd p₁ p₂) (pmfProd p₁ p₂)
    let J : PMF ((G × G) × (G × G)) :=
      μ.map fun ω ↦ ((ω.1.1 + ω.1.2 + ω.2.1 + ω.2.2, ω.1.2 + ω.2.2),
        (ω.1.1 + ω.1.2, ω.1.1 + ω.2.2))
    let νW₁ : PMF (G × G) := (pmfProd p₁ p₁).map fun x ↦ (x.1 + x.2, x.1)
    let νW₂ : PMF (G × G) := (pmfProd p₂ p₂).map fun x ↦ (x.1 + x.2, x.1)
    ((∑ sw' : G × G, ((J.map Prod.fst) sw').toReal *
        ruzsaDist p₀ ((conditionalSnd J sw').map Prod.fst)) - ruzsaDist p₀ p₁) +
      ((∑ sw' : G × G, ((J.map Prod.fst) sw').toReal *
          ruzsaDist q₀ ((conditionalSnd J sw').map Prod.snd)) - ruzsaDist q₀ p₂) ≤
      condRuzsaDist νW₁ νW₂ + (ruzsaDist p₁ p₁ + ruzsaDist p₂ p₂) / 2 := by
  classical
  intro μ J νW₁ νW₂
  let X₁ : (G × G) × (G × G) → G := fun ω ↦ ω.1.1
  let X₂ : (G × G) × (G × G) → G := fun ω ↦ ω.1.2
  let X₁' : (G × G) × (G × G) → G := fun ω ↦ ω.2.1
  let X₂' : (G × G) × (G × G) → G := fun ω ↦ ω.2.2
  let U : (G × G) × (G × G) → G := fun ω ↦ X₁ ω + X₂ ω
  let V : (G × G) × (G × G) → G := fun ω ↦ X₁ ω + X₂' ω
  let W : (G × G) × (G × G) → G := fun ω ↦ X₁ ω + X₁' ω
  let W' : (G × G) × (G × G) → G := fun ω ↦ X₂ ω + X₂' ω
  let S : (G × G) × (G × G) → G := fun ω ↦ X₁ ω + X₂ ω + X₁' ω + X₂' ω
  have hlaw_WW' : (μ.map fun ω ↦ (W ω, W' ω)) = pmfProd (pmfConv p₁ p₁) (pmfConv p₂ p₂) := by
    simp only [μ, W, W', X₁, X₂, X₁', X₂', pmfProd_eq_bind, pmfConv_eq_bind, PMF.map_bind,
      PMF.bind_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
    refine congrArg (PMF.bind p₁) (funext fun x₁ ↦ ?_)
    rw [PMF.bind_comm p₂ p₁]
  have hJ_fst : J.map Prod.fst = μ.map fun ω ↦ (S ω, W' ω) := by rw [PMF.map_comp]; rfl
  have hUV_eq_W' : ∀ ω, U ω + V ω = W' ω := fun ω ↦ by
    simp only [U, V, W', X₁, X₂, X₂']
    calc ω.1.1 + ω.1.2 + (ω.1.1 + ω.2.2) = (ω.1.1 + ω.1.1) + (ω.1.2 + ω.2.2) := by abel
      _ = ω.1.2 + ω.2.2 := by rw [h2, zero_add]
  have hcond_U : ∀ sw' : G × G, (J.map Prod.fst) sw' ≠ 0 →
      (conditionalSnd J sw').map Prod.fst =
        conditionalSnd (μ.map fun ω ↦ ((S ω, W' ω), U ω)) sw' := fun sw' hne ↦ by
    rw [conditionalSnd_map_snd_comm J Prod.fst hne, PMF.map_comp]; rfl
  let eWW' : G × G ≃ G × G :=
    { toFun := fun ww' ↦ (ww'.1 + ww'.2, ww'.2)
      invFun := fun sw' ↦ (sw'.1 + sw'.2, sw'.2)
      left_inv := fun ⟨w, w'⟩ ↦ Prod.ext (by dsimp; rw [add_assoc, h2, add_zero]) rfl
      right_inv := fun ⟨s, w'⟩ ↦ Prod.ext (by dsimp; rw [add_assoc, h2, add_zero]) rfl }
  have hJ_fst_ww' : ∀ w w' : G, (J.map Prod.fst) (w + w', w') =
      (pmfConv p₁ p₁) w * (pmfConv p₂ p₂) w' := fun w w' ↦ by
    rw [hJ_fst]
    have hmap : (μ.map fun ω ↦ (S ω, W' ω)) = (μ.map fun ω ↦ (W ω, W' ω)).map eWW' := by
      rw [PMF.map_comp]
      exact congrArg (fun f ↦ μ.map f) (funext fun ω ↦
        Prod.ext (by simp only [Function.comp_apply, eWW', Equiv.coe_fn_mk, S, W, W']; abel) rfl)
    rw [hmap, hlaw_WW', PMF.map_apply, tsum_eq_single (w, w')]
    · simp [eWW']
    · intro x hx
      have hne : (w + w', w') ≠ eWW' x := fun h ↦ hx (by
        have := congrArg eWW'.symm h; simpa [eWW', add_assoc, h2] using this.symm)
      simp [hne]
  have hU_conv : ∀ w w' : G, (pmfConv p₁ p₁) w ≠ 0 → (pmfConv p₂ p₂) w' ≠ 0 →
      (conditionalSnd J (w + w', w')).map Prod.fst =
        pmfConv (conditionalSnd νW₁ w) (conditionalSnd νW₂ w') := by
    intro w w' hw hw'
    have hsw_ne : (J.map Prod.fst) (w + w', w') ≠ 0 := by
      rw [hJ_fst_ww']; exact mul_ne_zero hw hw'
    rw [hcond_U (w + w', w') hsw_ne]
    have hfst : (μ.map fun ω ↦ ((S ω, W' ω), U ω)).map Prod.fst = J.map Prod.fst := by
      rw [hJ_fst, PMF.map_comp]; rfl
    have hpos : (w + w', w') ∈ ((μ.map fun ω ↦ ((S ω, W' ω), U ω)).map Prod.fst).support := by
      rw [hfst, PMF.mem_support_iff]; exact hsw_ne
    ext u
    rw [conditionalSnd_apply _ _ hpos, hfst, hJ_fst_ww']
    have hnum : (μ.map fun ω ↦ ((S ω, W' ω), U ω)) ((w + w', w'), u) =
        (pmfConv p₁ p₁) w * (pmfConv p₂ p₂) w' *
          pmfConv (conditionalSnd νW₁ w) (conditionalSnd νW₂ w') u := by
      let perm : (G × G) × (G × G) → (G × G) × (G × G) :=
        fun ω ↦ ((ω.1.1, ω.2.1), (ω.1.2, ω.2.2))
      have hlaw_perm : μ.map perm = pmfProd (pmfProd p₁ p₁) (pmfProd p₂ p₂) := by
        simp only [μ, perm, pmfProd_eq_bind, PMF.map_bind, PMF.bind_bind, PMF.bind_map,
          PMF.map_comp, Function.comp_def]
        refine congrArg (PMF.bind p₁) (funext fun x₁ ↦ ?_)
        rw [PMF.bind_comm p₂ p₁]
      have hre : (μ.map fun ω ↦ ((S ω, W' ω), U ω)) =
          (pmfProd (pmfProd p₁ p₁) (pmfProd p₂ p₂)).map fun z ↦
            ((z.1.1 + z.1.2 + (z.2.1 + z.2.2), z.2.1 + z.2.2), z.1.1 + z.2.1) := by
        rw [← hlaw_perm, PMF.map_comp]
        exact congrArg (fun f ↦ μ.map f) (funext fun ω ↦
          Prod.ext (Prod.ext (by
            simp only [Function.comp_apply, perm, S, X₁, X₂, X₁', X₂']; abel) rfl) rfl)
      rw [hre, PMF.map_apply, tsum_prod']
      conv_rhs => arg 2; rw [pmfConv_eq_map_add, PMF.map_apply, tsum_prod']
      rw [← ENNReal.tsum_mul_left]
      have hLHS_grp : (∑' z₁ : G × G, ∑' z₂ : G × G,
          if ((w + w', w'), u) =
              ((z₁.1 + z₁.2 + (z₂.1 + z₂.2), z₂.1 + z₂.2), z₁.1 + z₂.1) then
            pmfProd (pmfProd p₁ p₁) (pmfProd p₂ p₂) (z₁, z₂)
          else 0) =
          ∑' a : G, ∑' b : G, if u = a + b then νW₁ (w, a) * νW₂ (w', b) else 0 := by
        rw [tsum_prod']
        refine tsum_congr fun a ↦ ?_
        have hinner : (∑' a' : G, ∑' z₂ : G × G,
            if ((w + w', w'), u) =
                ((a + a' + (z₂.1 + z₂.2), z₂.1 + z₂.2), a + z₂.1) then
              pmfProd (pmfProd p₁ p₁) (pmfProd p₂ p₂) ((a, a'), z₂)
            else 0) =
            ∑' b : G, if u = a + b then
              (∑' a' : G, if w = a + a' then p₁ a * p₁ a' else 0) *
              (∑' b' : G, if w' = b + b' then p₂ b * p₂ b' else 0) else 0 := by
          have hswap : ∀ a' : G, (∑' z₂ : G × G,
              if ((w + w', w'), u) =
                  ((a + a' + (z₂.1 + z₂.2), z₂.1 + z₂.2), a + z₂.1) then
                pmfProd (pmfProd p₁ p₁) (pmfProd p₂ p₂) ((a, a'), z₂)
              else 0) =
              ∑' b : G, ∑' b' : G,
                if w = a + a' ∧ w' = b + b' ∧ u = a + b then
                  (p₁ a * p₁ a') * (p₂ b * p₂ b')
                else 0 := fun a' ↦ by
            rw [tsum_prod']
            refine tsum_congr fun b ↦ tsum_congr fun b' ↦ ?_
            have hiff : ((w + w', w'), u) = ((a + a' + (b + b'), b + b'), a + b) ↔
                w = a + a' ∧ w' = b + b' ∧ u = a + b := by
              simp only [Prod.mk.injEq]
              constructor
              · rintro ⟨⟨h1, h2'⟩, h3⟩
                refine ⟨?_, h2', h3⟩
                rw [← h2'] at h1
                exact add_right_cancel h1
              · rintro ⟨rfl, rfl, rfl⟩; exact ⟨⟨rfl, rfl⟩, rfl⟩
            simp [hiff]
          simp_rw [hswap]
          rw [tsum_comm]
          refine tsum_congr fun b ↦ ?_
          by_cases huab : u = a + b
          · simp only [huab, ↓reduceIte, and_true]
            rw [← ENNReal.tsum_mul_right]
            refine tsum_congr fun a' ↦ ?_
            rw [← ENNReal.tsum_mul_left]
            refine tsum_congr fun b' ↦ ?_
            by_cases h1 : w = a + a' <;> by_cases h2' : w' = b + b' <;> simp [h1, h2']
          · simp only [huab, ↓reduceIte, and_false]
            refine tsum_eq_zero_iff.mpr fun a' ↦ tsum_eq_zero_iff.mpr fun _ ↦ rfl
        rw [hinner]
        refine tsum_congr fun b ↦ ?_
        by_cases huab : u = a + b
        · simp only [huab, ↓reduceIte]
          have hv1 : νW₁ (w, a) = ∑' a' : G, if w = a + a' then p₁ a * p₁ a' else 0 := by
            rw [PMF.map_apply, tsum_prod', tsum_eq_single a]
            · refine tsum_congr fun a' ↦ by simp
            · intro a₁ ha₁; refine tsum_eq_zero_iff.mpr fun _ ↦ by simp [Ne.symm ha₁]
          have hv2 : νW₂ (w', b) = ∑' b' : G, if w' = b + b' then p₂ b * p₂ b' else 0 := by
            rw [PMF.map_apply, tsum_prod', tsum_eq_single b]
            · refine tsum_congr fun b' ↦ by simp
            · intro b₁ hb₁; refine tsum_eq_zero_iff.mpr fun _ ↦ by simp [Ne.symm hb₁]
          rw [hv1, hv2]
        · simp [huab]
      trans (∑' a : G, ∑' b : G, if u = a + b then νW₁ (w, a) * νW₂ (w', b) else 0)
      · exact (tsum_congr fun a ↦ tsum_congr fun b ↦
          ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)).trans hLHS_grp
      refine tsum_congr fun a ↦ ?_
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun b ↦ ?_
      by_cases huab : u = a + b
      · simp only [huab, ↓reduceIte, pmfProd_apply]
        have hm1 : (pmfConv p₁ p₁) w * conditionalSnd νW₁ w a = νW₁ (w, a) := by
          have := marginal_mul_conditionalSnd νW₁ w a
          have hfst1 : νW₁.map Prod.fst = pmfConv p₁ p₁ := by rw [PMF.map_comp]; rfl
          rwa [hfst1] at this
        have hm2 : (pmfConv p₂ p₂) w' * conditionalSnd νW₂ w' b = νW₂ (w', b) := by
          have := marginal_mul_conditionalSnd νW₂ w' b
          have hfst2 : νW₂.map Prod.fst = pmfConv p₂ p₂ := by rw [PMF.map_comp]; rfl
          rwa [hfst2] at this
        rw [← hm1, ← hm2]; ring
      · simp [huab]
    rw [hnum, div_eq_mul_inv, mul_right_comm,
      ENNReal.mul_inv_cancel (mul_ne_zero hw hw')
        (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
      one_mul]
  have hV_shift : ∀ w w' : G, (pmfConv p₁ p₁) w ≠ 0 → (pmfConv p₂ p₂) w' ≠ 0 →
      (conditionalSnd J (w + w', w')).map Prod.snd =
        ((conditionalSnd J (w + w', w')).map Prod.fst).map (· + w') := by
    intro w w' hw hw'
    have hsw_ne : (J.map Prod.fst) (w + w', w') ≠ 0 := by
      rw [hJ_fst_ww']; exact mul_ne_zero hw hw'
    rw [PMF.map_comp]
    refine map_congr_on_support _ _ _ fun uv huv ↦ ?_
    have hJsupp : J ((w + w', w'), uv) ≠ 0 := by
      have hm := marginal_mul_conditionalSnd J (w + w', w') uv
      rw [← hm]
      exact mul_ne_zero hsw_ne ((PMF.mem_support_iff _ _).mp huv)
    rw [← PMF.mem_support_iff, PMF.mem_support_map_iff] at hJsupp
    obtain ⟨ω, _, hω⟩ := hJsupp
    simp only [Prod.mk.injEq] at hω
    rcases hω with ⟨⟨_, hw'ω⟩, huv_ω⟩
    have hsum : uv.1 + uv.2 = w' := by
      have h1 : uv.1 = U ω := (Prod.mk.inj huv_ω).1.symm
      have h2' : uv.2 = V ω := (Prod.mk.inj huv_ω).2.symm
      rw [h1, h2', hUV_eq_W']
      exact hw'ω
    simp only [Function.comp_apply]
    calc uv.2 = uv.1 + (uv.1 + uv.2) := by rw [← add_assoc, h2, zero_add]
      _ = uv.1 + w' := by rw [hsum]
  have hP_re :
      ((∑ sw' : G × G, ((J.map Prod.fst) sw').toReal *
          ruzsaDist p₀ ((conditionalSnd J sw').map Prod.fst)) - ruzsaDist p₀ p₁) +
        ((∑ sw' : G × G, ((J.map Prod.fst) sw').toReal *
            ruzsaDist q₀ ((conditionalSnd J sw').map Prod.snd)) - ruzsaDist q₀ p₂) =
      ((∑ w : G, ∑ w' : G, ((pmfConv p₁ p₁) w).toReal * ((pmfConv p₂ p₂) w').toReal *
        (ruzsaDist p₀ (pmfConv (conditionalSnd νW₁ w) (conditionalSnd νW₂ w')) +
          ruzsaDist q₀ (pmfConv (conditionalSnd νW₁ w) (conditionalSnd νW₂ w')))) -
        ruzsaDist p₀ p₁ - ruzsaDist q₀ p₂) := by
    have hsumU : (∑ sw' : G × G, ((J.map Prod.fst) sw').toReal *
        ruzsaDist p₀ ((conditionalSnd J sw').map Prod.fst)) =
        ∑ w : G, ∑ w' : G, ((pmfConv p₁ p₁) w).toReal * ((pmfConv p₂ p₂) w').toReal *
          ruzsaDist p₀ (pmfConv (conditionalSnd νW₁ w) (conditionalSnd νW₂ w')) := by
      calc ∑ sw' : G × G, ((J.map Prod.fst) sw').toReal *
            ruzsaDist p₀ ((conditionalSnd J sw').map Prod.fst)
          = ∑ ww' : G × G, ((J.map Prod.fst) (eWW' ww')).toReal *
              ruzsaDist p₀ ((conditionalSnd J (eWW' ww')).map Prod.fst) :=
            (Fintype.sum_equiv eWW' _ _ fun _ ↦ rfl).symm
        _ = ∑ w : G, ∑ w' : G, ((pmfConv p₁ p₁) w).toReal * ((pmfConv p₂ p₂) w').toReal *
              ruzsaDist p₀ (pmfConv (conditionalSnd νW₁ w) (conditionalSnd νW₂ w')) := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun w' _ ↦ ?_
            simp only [eWW', Equiv.coe_fn_mk]
            rw [hJ_fst_ww', ENNReal.toReal_mul]
            by_cases hw : (pmfConv p₁ p₁) w = 0
            · simp [hw]
            by_cases hw' : (pmfConv p₂ p₂) w' = 0
            · simp [hw']
            rw [hU_conv w w' hw hw']
    have hsumV : (∑ sw' : G × G, ((J.map Prod.fst) sw').toReal *
        ruzsaDist q₀ ((conditionalSnd J sw').map Prod.snd)) =
        ∑ w : G, ∑ w' : G, ((pmfConv p₁ p₁) w).toReal * ((pmfConv p₂ p₂) w').toReal *
          ruzsaDist q₀ (pmfConv (conditionalSnd νW₁ w) (conditionalSnd νW₂ w')) := by
      calc ∑ sw' : G × G, ((J.map Prod.fst) sw').toReal *
            ruzsaDist q₀ ((conditionalSnd J sw').map Prod.snd)
          = ∑ ww' : G × G, ((J.map Prod.fst) (eWW' ww')).toReal *
              ruzsaDist q₀ ((conditionalSnd J (eWW' ww')).map Prod.snd) :=
            (Fintype.sum_equiv eWW' _ _ fun _ ↦ rfl).symm
        _ = ∑ w : G, ∑ w' : G, ((pmfConv p₁ p₁) w).toReal * ((pmfConv p₂ p₂) w').toReal *
              ruzsaDist q₀ (pmfConv (conditionalSnd νW₁ w) (conditionalSnd νW₂ w')) := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun w' _ ↦ ?_
            simp only [eWW', Equiv.coe_fn_mk]
            rw [hJ_fst_ww', ENNReal.toReal_mul]
            by_cases hw : (pmfConv p₁ p₁) w = 0
            · simp [hw]
            by_cases hw' : (pmfConv p₂ p₂) w' = 0
            · simp [hw']
            rw [hV_shift w w' hw hw', hU_conv w w' hw hw']
            have hshift := ruzsaDist_map_add_const q₀
              (pmfConv (conditionalSnd νW₁ w) (conditionalSnd νW₂ w')) 0 w'
            have hq0 : q₀.map (· + 0) = q₀ := by
              rw [show (fun x : G ↦ x + 0) = id from funext add_zero, PMF.map_id]
            rw [hq0] at hshift
            rw [hshift]
    simp only [hsumU, hsumV, mul_add, Finset.sum_add_distrib]
    ring
  have hpt : ∀ w w' : G,
      ruzsaDist p₀ (pmfConv (conditionalSnd νW₁ w) (conditionalSnd νW₂ w')) +
        ruzsaDist q₀ (pmfConv (conditionalSnd νW₁ w) (conditionalSnd νW₂ w')) ≤
      ruzsaDist (conditionalSnd νW₁ w) (conditionalSnd νW₂ w') +
        ruzsaDist p₀ (conditionalSnd νW₁ w) + ruzsaDist q₀ (conditionalSnd νW₂ w') := by
    intro w w'
    have hb1 := ruzsaDist_conv_sub_le h2 p₀ (conditionalSnd νW₁ w) (conditionalSnd νW₂ w')
    have hb2 := ruzsaDist_conv_sub_le h2 q₀ (conditionalSnd νW₂ w') (conditionalSnd νW₁ w)
    rw [pmfConv_comm (conditionalSnd νW₂ w') (conditionalSnd νW₁ w)] at hb2
    simp only [ruzsaDist_eq_sub] at hb1 hb2 ⊢
    linarith
  have havg_pt : (∑ w : G, ∑ w' : G, ((pmfConv p₁ p₁) w).toReal * ((pmfConv p₂ p₂) w').toReal *
      (ruzsaDist p₀ (pmfConv (conditionalSnd νW₁ w) (conditionalSnd νW₂ w')) +
        ruzsaDist q₀ (pmfConv (conditionalSnd νW₁ w) (conditionalSnd νW₂ w')))) ≤
      condRuzsaDist νW₁ νW₂ +
        (∑ w : G, ((νW₁.map Prod.fst) w).toReal * ruzsaDist p₀ (conditionalSnd νW₁ w)) +
        (∑ w' : G, ((νW₂.map Prod.fst) w').toReal * ruzsaDist q₀ (conditionalSnd νW₂ w')) := by
    have hle : (∑ w : G, ∑ w' : G, ((pmfConv p₁ p₁) w).toReal * ((pmfConv p₂ p₂) w').toReal *
        (ruzsaDist p₀ (pmfConv (conditionalSnd νW₁ w) (conditionalSnd νW₂ w')) +
          ruzsaDist q₀ (pmfConv (conditionalSnd νW₁ w) (conditionalSnd νW₂ w')))) ≤
        ∑ w : G, ∑ w' : G, ((pmfConv p₁ p₁) w).toReal * ((pmfConv p₂ p₂) w').toReal *
          (ruzsaDist (conditionalSnd νW₁ w) (conditionalSnd νW₂ w') +
            ruzsaDist p₀ (conditionalSnd νW₁ w) + ruzsaDist q₀ (conditionalSnd νW₂ w')) :=
      Finset.sum_le_sum fun w _ ↦ Finset.sum_le_sum fun w' _ ↦
        mul_le_mul_of_nonneg_left (hpt w w')
          (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    have hfst1 : νW₁.map Prod.fst = pmfConv p₁ p₁ := by rw [PMF.map_comp]; rfl
    have hfst2 : νW₂.map Prod.fst = pmfConv p₂ p₂ := by rw [PMF.map_comp]; rfl
    have hRHS : (∑ w : G, ∑ w' : G, ((pmfConv p₁ p₁) w).toReal * ((pmfConv p₂ p₂) w').toReal *
        (ruzsaDist (conditionalSnd νW₁ w) (conditionalSnd νW₂ w') +
          ruzsaDist p₀ (conditionalSnd νW₁ w) + ruzsaDist q₀ (conditionalSnd νW₂ w'))) =
        condRuzsaDist νW₁ νW₂ +
          (∑ w : G, ((νW₁.map Prod.fst) w).toReal * ruzsaDist p₀ (conditionalSnd νW₁ w)) +
          (∑ w' : G, ((νW₂.map Prod.fst) w').toReal * ruzsaDist q₀ (conditionalSnd νW₂ w')) := by
      simp only [mul_add, Finset.sum_add_distrib, condRuzsaDist_eq_sum, hfst1, hfst2]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        have : (∑ w' : G, ((pmfConv p₁ p₁) w).toReal * ((pmfConv p₂ p₂) w').toReal *
            ruzsaDist p₀ (conditionalSnd νW₁ w)) =
            (((pmfConv p₁ p₁) w).toReal * ruzsaDist p₀ (conditionalSnd νW₁ w)) *
              ∑ w' : G, ((pmfConv p₂ p₂) w').toReal := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w' _ ↦ by ring
        rw [this, sum_toReal, mul_one]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w' _ ↦ ?_
        have : (∑ w : G, ((pmfConv p₁ p₁) w).toReal * ((pmfConv p₂ p₂) w').toReal *
            ruzsaDist q₀ (conditionalSnd νW₂ w')) =
            (∑ w : G, ((pmfConv p₁ p₁) w).toReal) *
              (((pmfConv p₂ p₂) w').toReal * ruzsaDist q₀ (conditionalSnd νW₂ w')) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun w _ ↦ by ring
        rw [this, sum_toReal, one_mul]
    linarith
  have ha1 := condRuzsaDist_sub_le p₀ νW₁
  have ha2 := condRuzsaDist_sub_le q₀ νW₂
  have hsnd1 : νW₁.map Prod.snd = p₁ := by rw [PMF.map_comp]; exact pmfProd_map_fst p₁ p₁
  have hsnd2 : νW₂.map Prod.snd = p₂ := by rw [PMF.map_comp]; exact pmfProd_map_fst p₂ p₂
  have hmi1 : mutualInfo νW₁ = ruzsaDist p₁ p₁ := by
    rw [mutualInfo_eq_sub_entropies, hsnd1]
    have hfst : νW₁.map Prod.fst = pmfConv p₁ p₁ := by rw [PMF.map_comp]; rfl
    have hinj : Function.Injective (fun x : G × G ↦ (x.1 + x.2, x.1)) := by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h; simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 (add_left_cancel (h.2 ▸ h.1))
    rw [hfst, entropy_map_of_injective _ hinj, entropy_pmfProd]; simp only [ruzsaDist_eq_sub]; ring
  have hmi2 : mutualInfo νW₂ = ruzsaDist p₂ p₂ := by
    rw [mutualInfo_eq_sub_entropies, hsnd2]
    have hfst : νW₂.map Prod.fst = pmfConv p₂ p₂ := by rw [PMF.map_comp]; rfl
    have hinj : Function.Injective (fun x : G × G ↦ (x.1 + x.2, x.1)) := by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h; simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 (add_left_cancel (h.2 ▸ h.1))
    rw [hfst, entropy_map_of_injective _ hinj, entropy_pmfProd]; simp only [ruzsaDist_eq_sub]; ring
  rw [hsnd1, hmi1] at ha1; rw [hsnd2, hmi2] at ha2
  linarith

/-- Core contradiction step for Entropic PFR (Liao 2024): for `0 < η < 1/8`, any minimizer
`(p₁, p₂)` of `τ_η(q₁, q₂) = d[q₁; q₂] + η d[p₀; q₁] + η d[q₀; q₂]` satisfies `d[p₁; p₂] = 0`. -/
private theorem ruzsaDist_eq_zero_of_tau_minimizer {G : Type*} [Finite G] [AddCommGroup G]
    (h2 : ∀ x : G, x + x = 0)
    (p₀ q₀ p₁ p₂ : PMF G) {η : ℝ} (hη0 : 0 < η) (hη8 : η < 1 / 8)
    (hmin : ∀ q₁ q₂ : PMF G,
      ruzsaDist p₁ p₂ + η * ruzsaDist p₀ p₁ + η * ruzsaDist q₀ p₂ ≤
        ruzsaDist q₁ q₂ + η * ruzsaDist p₀ q₁ + η * ruzsaDist q₀ q₂) :
    ruzsaDist p₁ p₂ = 0 := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  -- Weighted form of `τ`-minimality over index `G × G`.
  have hmin_avg : ∀ (w : G × G → ℝ), (∀ a, 0 ≤ w a) → (∑ a, w a = 1) →
      ∀ (q₁ q₂ : G × G → PMF G),
        ruzsaDist p₁ p₂ - (∑ a, w a * ruzsaDist (q₁ a) (q₂ a)) ≤
          η * (((∑ a, w a * ruzsaDist p₀ (q₁ a)) - ruzsaDist p₀ p₁) +
            ((∑ a, w a * ruzsaDist q₀ (q₂ a)) - ruzsaDist q₀ p₂)) := by
    intro w hw hsum q₁ q₂
    have hterm : ∀ a : G × G, w a * (ruzsaDist p₁ p₂ + η * ruzsaDist p₀ p₁ + η * ruzsaDist q₀ p₂) ≤
        w a * (ruzsaDist (q₁ a) (q₂ a) + η * ruzsaDist p₀ (q₁ a) + η * ruzsaDist q₀ (q₂ a)) :=
      fun a ↦ mul_le_mul_of_nonneg_left (hmin (q₁ a) (q₂ a)) (hw a)
    have hsum_le := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ hterm a
    simp only [← Finset.sum_mul, hsum, one_mul, mul_add, Finset.sum_add_distrib] at hsum_le
    have h1 : (∑ a : G × G, w a * (η * ruzsaDist p₀ (q₁ a))) =
        η * ∑ a : G × G, w a * ruzsaDist p₀ (q₁ a) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ by ring
    have h2' : (∑ a : G × G, w a * (η * ruzsaDist q₀ (q₂ a))) =
        η * ∑ a : G × G, w a * ruzsaDist q₀ (q₂ a) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ by ring
    rw [h1, h2'] at hsum_le
    linarith
  -- Construct the 4-copy independent coupling `μ` of `(X₁, X₂, X̃₁, X̃₂) ~ (p₁, p₂, p₁, p₂)`.
  let μ : PMF ((G × G) × (G × G)) := pmfProd (pmfProd p₁ p₂) (pmfProd p₁ p₂)
  let X₁ : (G × G) × (G × G) → G := fun ω ↦ ω.1.1
  let X₂ : (G × G) × (G × G) → G := fun ω ↦ ω.1.2
  let X₁' : (G × G) × (G × G) → G := fun ω ↦ ω.2.1
  let X₂' : (G × G) × (G × G) → G := fun ω ↦ ω.2.2
  let U : (G × G) × (G × G) → G := fun ω ↦ X₁ ω + X₂ ω
  let U' : (G × G) × (G × G) → G := fun ω ↦ X₁' ω + X₂' ω
  let V : (G × G) × (G × G) → G := fun ω ↦ X₁ ω + X₂' ω
  let V' : (G × G) × (G × G) → G := fun ω ↦ X₂ ω + X₁' ω
  let W : (G × G) × (G × G) → G := fun ω ↦ X₁ ω + X₁' ω
  let W' : (G × G) × (G × G) → G := fun ω ↦ X₂ ω + X₂' ω
  let S : (G × G) × (G × G) → G := fun ω ↦ X₁ ω + X₂ ω + X₁' ω + X₂' ω
  set k : ℝ := ruzsaDist p₁ p₂
  set D₁ : ℝ := ruzsaDist p₁ p₁
  set D₂ : ℝ := ruzsaDist p₂ p₂
  set dU : ℝ := ruzsaDist (pmfConv p₁ p₂) (pmfConv p₁ p₂)
  set dW : ℝ := ruzsaDist (pmfConv p₁ p₁) (pmfConv p₂ p₂)
  set I₁ : ℝ := condMutualInfo (μ.map fun ω ↦ (S ω, U ω, V ω))
  set I₂ : ℝ := condMutualInfo (μ.map fun ω ↦ (S ω, U ω, W ω))
  -- Basic marginal laws of `μ`.
  have hlaw_UU' : (μ.map fun ω ↦ (U ω, U' ω)) = pmfProd (pmfConv p₁ p₂) (pmfConv p₁ p₂) := by
    simp only [μ, U, U', X₁, X₂, X₁', X₂', pmfProd_eq_bind, pmfConv_eq_bind, PMF.map_bind,
      PMF.bind_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
  have hlaw_VV' : (μ.map fun ω ↦ (V ω, V' ω)) = pmfProd (pmfConv p₁ p₂) (pmfConv p₂ p₁) := by
    simp only [μ, V, V', X₁, X₂, X₁', X₂', pmfProd_eq_bind, pmfConv_eq_bind, PMF.map_bind,
      PMF.bind_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
    refine congrArg (PMF.bind p₁) (funext fun x₁ ↦ ?_)
    have hmap_l : ∀ x₂ x₁' : G, p₂.map (fun x₂' ↦ (x₁ + x₂', x₂ + x₁')) =
        p₂.bind (fun x₂' ↦ PMF.pure (x₁ + x₂', x₂ + x₁')) := fun _ _ ↦ rfl
    have hmap_r : ∀ x₂' x₂ : G, p₁.map (fun x₁' ↦ (x₁ + x₂', x₂ + x₁')) =
        p₁.bind (fun x₁' ↦ PMF.pure (x₁ + x₂', x₂ + x₁')) := fun _ _ ↦ rfl
    simp_rw [hmap_l, hmap_r]
    have hinner : ∀ x₂ : G, (p₁.bind fun x₁' ↦ p₂.bind fun x₂' ↦ PMF.pure (x₁ + x₂', x₂ + x₁')) =
        p₂.bind fun x₂' ↦ p₁.bind fun x₁' ↦ PMF.pure (x₁ + x₂', x₂ + x₁') := fun x₂ ↦
      PMF.bind_comm p₁ p₂ _
    simp_rw [hinner]
    rw [PMF.bind_comm p₂ p₂]
  have hlaw_WW' : (μ.map fun ω ↦ (W ω, W' ω)) = pmfProd (pmfConv p₁ p₁) (pmfConv p₂ p₂) := by
    simp only [μ, W, W', X₁, X₂, X₁', X₂', pmfProd_eq_bind, pmfConv_eq_bind, PMF.map_bind,
      PMF.bind_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
    refine congrArg (PMF.bind p₁) (funext fun x₁ ↦ ?_)
    rw [PMF.bind_comm p₂ p₁]
  have hlaw_U : μ.map U = pmfConv p₁ p₂ := by
    calc μ.map U = (μ.map fun ω ↦ (U ω, U' ω)).map Prod.fst := by rw [PMF.map_comp]; rfl
      _ = pmfConv p₁ p₂ := by rw [hlaw_UU', pmfProd_map_fst]
  have hlaw_V : μ.map V = pmfConv p₁ p₂ := by
    calc μ.map V = (μ.map fun ω ↦ (V ω, V' ω)).map Prod.fst := by rw [PMF.map_comp]; rfl
      _ = pmfConv p₁ p₂ := by rw [hlaw_VV', pmfProd_map_fst]
  have hlaw_W : μ.map W = pmfConv p₁ p₁ := by
    calc μ.map W = (μ.map fun ω ↦ (W ω, W' ω)).map Prod.fst := by rw [PMF.map_comp]; rfl
      _ = pmfConv p₁ p₁ := by rw [hlaw_WW', pmfProd_map_fst]
  have hlaw_W' : μ.map W' = pmfConv p₂ p₂ := by
    calc μ.map W' = (μ.map fun ω ↦ (W ω, W' ω)).map Prod.snd := by rw [PMF.map_comp]; rfl
      _ = pmfConv p₂ p₂ := by rw [hlaw_WW', pmfProd_map_snd]
  have hlaw_S_U : μ.map S = pmfConv (pmfConv p₁ p₂) (pmfConv p₁ p₂) := by
    have hcomp : μ.map S = (μ.map fun ω ↦ (U ω, U' ω)).map (fun ab ↦ ab.1 + ab.2) := by
      rw [PMF.map_comp]
      exact congrArg (fun f ↦ μ.map f) (funext fun ω ↦ by
        simp only [Function.comp_apply, S, U, U']; abel)
    rw [hcomp, hlaw_UU']; rfl
  have hlaw_S_W : μ.map S = pmfConv (pmfConv p₁ p₁) (pmfConv p₂ p₂) := by
    have hcomp : μ.map S = (μ.map fun ω ↦ (W ω, W' ω)).map (fun ab ↦ ab.1 + ab.2) := by
      rw [PMF.map_comp]
      exact congrArg (fun f ↦ μ.map f) (funext fun ω ↦ by
        simp only [Function.comp_apply, S, W, W']; abel)
    rw [hcomp, hlaw_WW']; rfl
  -- Exact entropies of `(S, U)`, `(S, V)`, `(S, W)`, `(S, W')`, and `(S, U, V) ↔ (S, U, W)`.
  have hSU : entropy (μ.map fun ω ↦ (S ω, U ω)) = 2 * entropy (pmfConv p₁ p₂) := by
    have h1 : entropy (μ.map fun ω ↦ (S ω, U ω)) = entropy (μ.map fun ω ↦ (U ω, U' ω)) :=
      entropy_map_eq_of_comp μ (F := fun ω ↦ (U ω, U' ω))
        (e := fun ab : G × G ↦ (ab.1 + ab.2, ab.1))
        (fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by
          simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 (add_left_cancel (h.2 ▸ h.1)))
        (fun ω _ ↦ Prod.ext (by simp only [S, U, U']; abel) rfl)
    rw [h1, hlaw_UU', entropy_pmfProd]; ring
  have hSV : entropy (μ.map fun ω ↦ (S ω, V ω)) = 2 * entropy (pmfConv p₁ p₂) := by
    have h1 : entropy (μ.map fun ω ↦ (S ω, V ω)) = entropy (μ.map fun ω ↦ (V ω, V' ω)) :=
      entropy_map_eq_of_comp μ (F := fun ω ↦ (V ω, V' ω))
        (e := fun ab : G × G ↦ (ab.1 + ab.2, ab.1))
        (fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by
          simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 (add_left_cancel (h.2 ▸ h.1)))
        (fun ω _ ↦ Prod.ext (by simp only [S, V, V']; abel) rfl)
    rw [h1, hlaw_VV', entropy_pmfProd, pmfConv_comm p₂ p₁]; ring
  have hSW : entropy (μ.map fun ω ↦ (S ω, W ω)) =
      entropy (pmfConv p₁ p₁) + entropy (pmfConv p₂ p₂) := by
    have h1 : entropy (μ.map fun ω ↦ (S ω, W ω)) = entropy (μ.map fun ω ↦ (W ω, W' ω)) :=
      entropy_map_eq_of_comp μ (F := fun ω ↦ (W ω, W' ω))
        (e := fun ab : G × G ↦ (ab.1 + ab.2, ab.1))
        (fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by
          simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 (add_left_cancel (h.2 ▸ h.1)))
        (fun ω _ ↦ Prod.ext (by simp only [S, W, W']; abel) rfl)
    rw [h1, hlaw_WW', entropy_pmfProd]
  have hSW' : entropy (μ.map fun ω ↦ (S ω, W' ω)) =
      entropy (pmfConv p₁ p₁) + entropy (pmfConv p₂ p₂) := by
    have h1 : entropy (μ.map fun ω ↦ (S ω, W' ω)) = entropy (μ.map fun ω ↦ (W ω, W' ω)) :=
      entropy_map_eq_of_comp μ (F := fun ω ↦ (W ω, W' ω))
        (e := fun ab : G × G ↦ (ab.1 + ab.2, ab.2))
        (fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by
          simp only [Prod.mk.injEq] at h; exact Prod.ext (add_right_cancel (h.2 ▸ h.1)) h.2)
        (fun ω _ ↦ Prod.ext (by simp only [S, W, W']; abel) rfl)
    rw [h1, hlaw_WW', entropy_pmfProd]
  have hSUV_eq_SUW : entropy (μ.map fun ω ↦ (S ω, U ω, V ω)) =
      entropy (μ.map fun ω ↦ (S ω, U ω, W ω)) := by
    refine entropy_map_eq_of_comp μ (F := fun ω ↦ (S ω, U ω, W ω))
      (e := fun t : G × G × G ↦ (t.1, t.2.1, t.1 + t.2.1 + t.2.2)) ?_ ?_
    · rintro ⟨s₁, u₁, w₁⟩ ⟨s₂, u₂, w₂⟩ h
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, h3⟩
      exact Prod.ext rfl (Prod.ext rfl (add_left_cancel h3))
    · intro ω _
      simp only [Prod.mk.injEq, true_and]
      calc V ω = X₁ ω + X₂' ω := rfl
        _ = (X₁ ω + X₁ ω) + (X₂ ω + X₂ ω) + (X₁' ω + X₁' ω) + (X₁ ω + X₂' ω) := by
            simp [h2]
        _ = S ω + U ω + W ω := by simp only [S, U, W]; abel
  -- Exact algebraic identities: `I₂ - I₁ = D₁ + D₂ - 2k` and `k + dU = (D₁ + D₂)/2 + dW`.
  have hI_diff : I₂ - I₁ = D₁ + D₂ - 2 * k := by
    have h1 : I₁ = 4 * entropy (pmfConv p₁ p₂) - entropy (μ.map fun ω ↦ (S ω, U ω, V ω)) -
        entropy (μ.map S) := by
      simp only [I₁, condMutualInfo_map, hSU, hSV]; ring
    have h2' : I₂ = 2 * entropy (pmfConv p₁ p₂) + entropy (pmfConv p₁ p₁) +
        entropy (pmfConv p₂ p₂) - entropy (μ.map fun ω ↦ (S ω, U ω, V ω)) -
        entropy (μ.map S) := by
      simp only [I₂, condMutualInfo_map, hSU, hSW, hSUV_eq_SUW]; ring
    rw [h1, h2']
    simp only [D₁, D₂, k, ruzsaDist_eq_sub]
    ring
  have hkdU_eq : k + dU = (D₁ + D₂) / 2 + dW := by
    have hS1 : entropy (pmfConv (pmfConv p₁ p₂) (pmfConv p₁ p₂)) = entropy (μ.map S) := by
      rw [hlaw_S_U]
    have hS2 : entropy (pmfConv (pmfConv p₁ p₁) (pmfConv p₂ p₂)) = entropy (μ.map S) := by
      rw [hlaw_S_W]
    simp only [k, dU, D₁, D₂, dW, ruzsaDist_eq_sub, hS1, hS2]
    ring
  -- Step 1 (Fibring 1): `I₁ ≤ 2 η k`.
  have hI₁_le : I₁ ≤ 2 * η * k := by
    have hfib := fibring_identity (pmfProd p₁ p₂) (pmfProd p₂ p₁)
    dsimp only at hfib
    have hLHS : ruzsaDist (pmfProd p₁ p₂) (pmfProd p₂ p₁) = 2 * k := by
      rw [ruzsaDist_pmfProd, ruzsaDist_comm p₂ p₁]; ring
    have hπ1 : (pmfProd p₁ p₂).map (fun x : G × G ↦ x.1 + x.2) = pmfConv p₁ p₂ := rfl
    have hπ2 : (pmfProd p₂ p₁).map (fun x : G × G ↦ x.1 + x.2) = pmfConv p₁ p₂ := by
      exact pmfConv_comm p₂ p₁
    -- Identify the conditional Ruzsa distance term with `d[X₁ | U; X₂ | U]`.
    let ν₁ : PMF (G × G) := (pmfProd p₁ p₂).map fun x ↦ (x.1 + x.2, x.1)
    let ν₂ : PMF (G × G) := (pmfProd p₂ p₁).map fun x ↦ (x.1 + x.2, x.1)
    have hcond_eq : condRuzsaDist ((pmfProd p₁ p₂).map fun x ↦ (x.1 + x.2, x))
        ((pmfProd p₂ p₁).map fun x ↦ (x.1 + x.2, x)) = condRuzsaDist ν₁ ν₂ := by
      simp only [condRuzsaDist_eq_sum]
      have hfst1 : ((pmfProd p₁ p₂).map fun x : G × G ↦ (x.1 + x.2, x)).map Prod.fst =
          pmfConv p₁ p₂ := by rw [PMF.map_comp]; rfl
      have hfst2 : ((pmfProd p₂ p₁).map fun x : G × G ↦ (x.1 + x.2, x)).map Prod.fst =
          pmfConv p₁ p₂ := by rw [PMF.map_comp]; exact pmfConv_comm p₂ p₁
      have hfst1' : ν₁.map Prod.fst = pmfConv p₁ p₂ := by rw [PMF.map_comp]; rfl
      have hfst2' : ν₂.map Prod.fst = pmfConv p₁ p₂ := by
        rw [PMF.map_comp]; exact pmfConv_comm p₂ p₁
      rw [hfst1, hfst2, hfst1', hfst2']
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun u' _ ↦ ?_
      by_cases hu : (pmfConv p₁ p₂) u = 0
      · simp [hu]
      by_cases hu' : (pmfConv p₁ p₂) u' = 0
      · simp [hu']
      congr 1
      have hsupp1 : ∀ x ∈ (conditionalSnd ((pmfProd p₁ p₂).map fun x ↦ (x.1 + x.2, x)) u).support,
          x.1 + x.2 = u := fun x hx ↦
        eq_of_mem_support_conditionalSnd_map (pmfProd p₁ p₂) (fun x ↦ x.1 + x.2) hu hx
      have hsupp2 : ∀ y ∈ (conditionalSnd ((pmfProd p₂ p₁).map fun x ↦ (x.1 + x.2, x)) u').support,
          y.1 + y.2 = u' := fun y hy ↦
        eq_of_mem_support_conditionalSnd_map (pmfProd p₂ p₁) (fun x ↦ x.1 + x.2)
          (by change (pmfConv p₂ p₁) u' ≠ 0; rwa [pmfConv_comm p₂ p₁]) hy
      rw [ruzsaDist_prod_eq_fst_of_sum_const hsupp1 hsupp2]
      have hmap1 : (conditionalSnd ((pmfProd p₁ p₂).map fun x ↦ (x.1 + x.2, x)) u).map Prod.fst =
          conditionalSnd ν₁ u := by
        rw [conditionalSnd_map_snd_comm _ Prod.fst (by rwa [hfst1]), PMF.map_comp]; rfl
      have hmap2 : (conditionalSnd ((pmfProd p₂ p₁).map fun x ↦ (x.1 + x.2, x)) u').map Prod.fst =
          conditionalSnd ν₂ u' := by
        rw [conditionalSnd_map_snd_comm _ Prod.fst (by rwa [hfst2]), PMF.map_comp]; rfl
      rw [hmap1, hmap2]
    -- Identify the `condMutualInfo` term in Fibring 1 with `I₁`.
    have hcmi1 : condMutualInfo ((pmfProd (pmfProd p₁ p₂) (pmfProd p₂ p₁)).map fun z ↦
        ((z.1 + z.2).1 + (z.1 + z.2).2, z.1 + z.2, (z.1.1 + z.1.2, z.2.1 + z.2.2))) = I₁ := by
      let swap2 : (G × G) × (G × G) → (G × G) × (G × G) := fun ω ↦ (ω.1, ω.2.2, ω.2.1)
      have hlaw_swap : μ.map swap2 = pmfProd (pmfProd p₁ p₂) (pmfProd p₂ p₁) := by
        have hs := pmfProd_swap p₁ p₂
        change (pmfProd (pmfProd p₁ p₂) (pmfProd p₁ p₂)).map swap2 =
          pmfProd (pmfProd p₁ p₂) (pmfProd p₂ p₁)
        simp only [pmfProd_eq_bind]
        rw [PMF.map_bind]
        refine congrArg (PMF.bind (pmfProd p₁ p₂)) (funext fun x ↦ ?_)
        rw [PMF.map_comp]
        calc (pmfProd p₁ p₂).map (swap2 ∘ (x, ·))
            = ((pmfProd p₁ p₂).map Prod.swap).map (x, ·) := by rw [PMF.map_comp]; rfl
          _ = (pmfProd p₂ p₁).map (x, ·) := by rw [hs]
      simp only [I₁]
      rw [← hlaw_swap, PMF.map_comp, condMutualInfo_symm_aux μ S U V]
      simp only [Function.comp_def, condMutualInfo_map]
      have hC : (μ.map fun ω ↦ ((swap2 ω).1 + (swap2 ω).2).1 + ((swap2 ω).1 + (swap2 ω).2).2) =
          μ.map S :=
        congrArg (fun f ↦ μ.map f) (funext fun ω ↦ by
          simp only [swap2, S, X₁, X₂, X₁', X₂', Prod.fst_add, Prod.snd_add]; abel)
      have hCA : entropy (μ.map fun ω ↦
          (((swap2 ω).1 + (swap2 ω).2).1 + ((swap2 ω).1 + (swap2 ω).2).2,
            (swap2 ω).1 + (swap2 ω).2)) = entropy (μ.map fun ω ↦ (S ω, V ω)) :=
        entropy_map_eq_of_comp μ (F := fun ω ↦ (S ω, V ω))
          (e := fun sv : G × G ↦ (sv.1, (sv.2, sv.1 + sv.2)))
          (fun ⟨s₁, v₁⟩ ⟨s₂, v₂⟩ h ↦ by
            simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.1)
          (fun ω _ ↦ Prod.ext
            (by simp only [swap2, S, X₁, X₂, X₁', X₂', Prod.fst_add, Prod.snd_add]; abel)
            (Prod.ext rfl (by
              simp only [swap2, S, V, X₁, X₂, X₁', X₂', Prod.snd_add]
              calc ω.1.2 + ω.2.1 = (ω.1.1 + ω.1.1) + (ω.2.2 + ω.2.2) + (ω.1.2 + ω.2.1) := by
                    simp [h2]
                _ = ω.1.1 + ω.1.2 + ω.2.1 + ω.2.2 + (ω.1.1 + ω.2.2) := by abel)))
      have hCB : entropy (μ.map fun ω ↦
          (((swap2 ω).1 + (swap2 ω).2).1 + ((swap2 ω).1 + (swap2 ω).2).2,
            ((swap2 ω).1.1 + (swap2 ω).1.2, (swap2 ω).2.1 + (swap2 ω).2.2))) =
          entropy (μ.map fun ω ↦ (S ω, U ω)) :=
        entropy_map_eq_of_comp μ (F := fun ω ↦ (S ω, U ω))
          (e := fun su : G × G ↦ (su.1, (su.2, su.1 + su.2)))
          (fun ⟨s₁, u₁⟩ ⟨s₂, u₂⟩ h ↦ by
            simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.1)
          (fun ω _ ↦ Prod.ext
            (by simp only [swap2, S, X₁, X₂, X₁', X₂', Prod.fst_add, Prod.snd_add]; abel)
            (Prod.ext rfl (by
              simp only [swap2, S, U, X₁, X₂, X₁', X₂']
              calc ω.2.2 + ω.2.1 = (ω.1.1 + ω.1.1) + (ω.1.2 + ω.1.2) + (ω.2.2 + ω.2.1) := by
                    simp [h2]
                _ = ω.1.1 + ω.1.2 + ω.2.1 + ω.2.2 + (ω.1.1 + ω.1.2) := by abel)))
      have hCAB : entropy (μ.map fun ω ↦
          (((swap2 ω).1 + (swap2 ω).2).1 + ((swap2 ω).1 + (swap2 ω).2).2,
            (swap2 ω).1 + (swap2 ω).2,
            ((swap2 ω).1.1 + (swap2 ω).1.2, (swap2 ω).2.1 + (swap2 ω).2.2))) =
          entropy (μ.map fun ω ↦ (S ω, V ω, U ω)) :=
        entropy_map_eq_of_comp μ (F := fun ω ↦ (S ω, V ω, U ω))
          (e := fun svu : G × G × G ↦ (svu.1, (svu.2.1, svu.1 + svu.2.1),
            (svu.2.2, svu.1 + svu.2.2)))
          (fun ⟨s₁, v₁, u₁⟩ ⟨s₂, v₂, u₂⟩ h ↦ by
            simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (Prod.ext h.2.1.1 h.2.2.1))
          (fun ω _ ↦ Prod.ext
            (by simp only [swap2, S, X₁, X₂, X₁', X₂', Prod.fst_add, Prod.snd_add]; abel)
            (Prod.ext
              (Prod.ext rfl (by
                simp only [swap2, S, V, X₁, X₂, X₁', X₂', Prod.snd_add]
                calc ω.1.2 + ω.2.1 = (ω.1.1 + ω.1.1) + (ω.2.2 + ω.2.2) + (ω.1.2 + ω.2.1) := by
                      simp [h2]
                  _ = ω.1.1 + ω.1.2 + ω.2.1 + ω.2.2 + (ω.1.1 + ω.2.2) := by abel))
              (Prod.ext rfl (by
                simp only [swap2, S, U, X₁, X₂, X₁', X₂']
                calc ω.2.2 + ω.2.1 = (ω.1.1 + ω.1.1) + (ω.1.2 + ω.1.2) + (ω.2.2 + ω.2.1) := by
                      simp [h2]
                  _ = ω.1.1 + ω.1.2 + ω.2.1 + ω.2.2 + (ω.1.1 + ω.1.2) := by abel))))
      change entropy (μ.map fun ω ↦ (((swap2 ω).1 + (swap2 ω).2).1 + ((swap2 ω).1 + (swap2 ω).2).2,
          (swap2 ω).1 + (swap2 ω).2)) +
        entropy (μ.map fun ω ↦ (((swap2 ω).1 + (swap2 ω).2).1 + ((swap2 ω).1 + (swap2 ω).2).2,
          ((swap2 ω).1.1 + (swap2 ω).1.2, (swap2 ω).2.1 + (swap2 ω).2.2))) -
        entropy (μ.map fun ω ↦ (((swap2 ω).1 + (swap2 ω).2).1 + ((swap2 ω).1 + (swap2 ω).2).2,
          (swap2 ω).1 + (swap2 ω).2,
          ((swap2 ω).1.1 + (swap2 ω).1.2, (swap2 ω).2.1 + (swap2 ω).2.2))) -
        entropy (μ.map fun ω ↦ ((swap2 ω).1 + (swap2 ω).2).1 + ((swap2 ω).1 + (swap2 ω).2).2) = _
      rw [hCA, hCB, hCAB, hC]
    rw [hLHS, hπ1, hπ2, hcond_eq, hcmi1] at hfib
    -- Lower bound `dU` via `hmin` + Lemma B.
    have hdU_ge : k - dU ≤ η * k := by
      have hm := hmin (pmfConv p₁ p₂) (pmfConv p₁ p₂)
      have hb1 := ruzsaDist_conv_sub_le h2 p₀ p₁ p₂
      have hb2 := ruzsaDist_conv_sub_le h2 q₀ p₂ p₁
      rw [pmfConv_comm p₂ p₁] at hb2
      have hsum_b : (ruzsaDist p₀ (pmfConv p₁ p₂) - ruzsaDist p₀ p₁) +
          (ruzsaDist q₀ (pmfConv p₁ p₂) - ruzsaDist q₀ p₂) ≤ k := by
        have hk_val : k = (entropy (pmfConv p₁ p₂) - entropy p₁) / 2 +
            (entropy (pmfConv p₁ p₂) - entropy p₂) / 2 := by
          simp only [k, ruzsaDist_eq_sub]; ring
        linarith
      nlinarith
    -- Lower bound `condRuzsaDist ν₁ ν₂` via `hmin_avg` + Lemma A.
    have hcond_ge : k - condRuzsaDist ν₁ ν₂ ≤ η * k := by
      have hm := hmin_avg
        (fun uu' ↦ ((ν₁.map Prod.fst) uu'.1).toReal * ((ν₂.map Prod.fst) uu'.2).toReal)
        (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (by rw [Fintype.sum_prod_type]; dsimp only; rw [← Finset.sum_mul_sum, sum_toReal,
          sum_toReal, mul_one])
        (fun uu' ↦ conditionalSnd ν₁ uu'.1) (fun uu' ↦ conditionalSnd ν₂ uu'.2)
      have hsum_c : (∑ uu' : G × G, ((ν₁.map Prod.fst) uu'.1).toReal *
          ((ν₂.map Prod.fst) uu'.2).toReal *
          ruzsaDist (conditionalSnd ν₁ uu'.1) (conditionalSnd ν₂ uu'.2)) = condRuzsaDist ν₁ ν₂ := by
        rw [Fintype.sum_prod_type]; rfl
      have hsum_1 : (∑ uu' : G × G, ((ν₁.map Prod.fst) uu'.1).toReal *
          ((ν₂.map Prod.fst) uu'.2).toReal * ruzsaDist p₀ (conditionalSnd ν₁ uu'.1)) =
          ∑ u : G, ((ν₁.map Prod.fst) u).toReal * ruzsaDist p₀ (conditionalSnd ν₁ u) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have : (∑ u' : G, ((ν₁.map Prod.fst) u).toReal * ((ν₂.map Prod.fst) u').toReal *
            ruzsaDist p₀ (conditionalSnd ν₁ u)) =
            (((ν₁.map Prod.fst) u).toReal * ruzsaDist p₀ (conditionalSnd ν₁ u)) *
              ∑ u' : G, ((ν₂.map Prod.fst) u').toReal := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u' _ ↦ by ring
        rw [this, sum_toReal, mul_one]
      have hsum_2 : (∑ uu' : G × G, ((ν₁.map Prod.fst) uu'.1).toReal *
          ((ν₂.map Prod.fst) uu'.2).toReal * ruzsaDist q₀ (conditionalSnd ν₂ uu'.2)) =
          ∑ u' : G, ((ν₂.map Prod.fst) u').toReal * ruzsaDist q₀ (conditionalSnd ν₂ u') := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun u' _ ↦ ?_
        have : (∑ u : G, ((ν₁.map Prod.fst) u).toReal * ((ν₂.map Prod.fst) u').toReal *
            ruzsaDist q₀ (conditionalSnd ν₂ u')) =
            (∑ u : G, ((ν₁.map Prod.fst) u).toReal) *
              (((ν₂.map Prod.fst) u').toReal * ruzsaDist q₀ (conditionalSnd ν₂ u')) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ ↦ by ring
        rw [this, sum_toReal, one_mul]
      rw [hsum_c, hsum_1, hsum_2] at hm
      have ha1 := condRuzsaDist_sub_le p₀ ν₁
      have ha2 := condRuzsaDist_sub_le q₀ ν₂
      have hsnd1 : ν₁.map Prod.snd = p₁ := by rw [PMF.map_comp]; exact pmfProd_map_fst p₁ p₂
      have hsnd2 : ν₂.map Prod.snd = p₂ := by rw [PMF.map_comp]; exact pmfProd_map_fst p₂ p₁
      have hmi1 : mutualInfo ν₁ = entropy (pmfConv p₁ p₂) - entropy p₂ := by
        rw [mutualInfo_eq_sub_entropies, hsnd1]
        have hfst : ν₁.map Prod.fst = pmfConv p₁ p₂ := by rw [PMF.map_comp]; rfl
        have hinj : Function.Injective (fun x : G × G ↦ (x.1 + x.2, x.1)) := by
          rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h; simp only [Prod.mk.injEq] at h
          exact Prod.ext h.2 (add_left_cancel (h.2 ▸ h.1))
        rw [hfst, entropy_map_of_injective _ hinj, entropy_pmfProd]; ring
      have hmi2 : mutualInfo ν₂ = entropy (pmfConv p₁ p₂) - entropy p₁ := by
        rw [mutualInfo_eq_sub_entropies, hsnd2]
        have hfst : ν₂.map Prod.fst = pmfConv p₁ p₂ := by
          rw [PMF.map_comp]; exact pmfConv_comm p₂ p₁
        have hinj : Function.Injective (fun x : G × G ↦ (x.1 + x.2, x.1)) := by
          rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h; simp only [Prod.mk.injEq] at h
          exact Prod.ext h.2 (add_left_cancel (h.2 ▸ h.1))
        rw [hfst, entropy_map_of_injective _ hinj, entropy_pmfProd]; ring
      rw [hsnd1, hmi1] at ha1; rw [hsnd2, hmi2] at ha2
      have hsum_a : ((∑ u, ((ν₁.map Prod.fst) u).toReal * ruzsaDist p₀ (conditionalSnd ν₁ u)) -
          ruzsaDist p₀ p₁) +
          ((∑ u', ((ν₂.map Prod.fst) u').toReal * ruzsaDist q₀ (conditionalSnd ν₂ u')) -
            ruzsaDist q₀ p₂) ≤ k := by
        have hk_val : k = (entropy (pmfConv p₁ p₂) - entropy p₂) / 2 +
            (entropy (pmfConv p₁ p₂) - entropy p₁) / 2 := by
          simp only [k, ruzsaDist_eq_sub]; ring
        linarith
      nlinarith
    linarith
  -- Step 2 (Fibring 2): `dW + d[X₁|W; X₂|W'] + I₂ = 2k` and `I₂ ≤ η (D₁ + D₂)`.
  let νW₁ : PMF (G × G) := (pmfProd p₁ p₁).map fun x ↦ (x.1 + x.2, x.1)
  let νW₂ : PMF (G × G) := (pmfProd p₂ p₂).map fun x ↦ (x.1 + x.2, x.1)
  have hfib2 : dW + condRuzsaDist νW₁ νW₂ + I₂ = 2 * k := by
    have hfib := fibring_identity (pmfProd p₁ p₁) (pmfProd p₂ p₂)
    dsimp only at hfib
    have hLHS : ruzsaDist (pmfProd p₁ p₁) (pmfProd p₂ p₂) = 2 * k := by
      rw [ruzsaDist_pmfProd]; ring
    have hcond_eq : condRuzsaDist ((pmfProd p₁ p₁).map fun x ↦ (x.1 + x.2, x))
        ((pmfProd p₂ p₂).map fun x ↦ (x.1 + x.2, x)) = condRuzsaDist νW₁ νW₂ := by
      simp only [condRuzsaDist_eq_sum]
      have hfst1 : ((pmfProd p₁ p₁).map fun x : G × G ↦ (x.1 + x.2, x)).map Prod.fst =
          pmfConv p₁ p₁ := by rw [PMF.map_comp]; rfl
      have hfst2 : ((pmfProd p₂ p₂).map fun x : G × G ↦ (x.1 + x.2, x)).map Prod.fst =
          pmfConv p₂ p₂ := by rw [PMF.map_comp]; rfl
      have hfst1' : νW₁.map Prod.fst = pmfConv p₁ p₁ := by rw [PMF.map_comp]; rfl
      have hfst2' : νW₂.map Prod.fst = pmfConv p₂ p₂ := by rw [PMF.map_comp]; rfl
      rw [hfst1, hfst2, hfst1', hfst2']
      refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun w' _ ↦ ?_
      by_cases hw : (pmfConv p₁ p₁) w = 0
      · simp [hw]
      by_cases hw' : (pmfConv p₂ p₂) w' = 0
      · simp [hw']
      congr 1
      have hsupp1 : ∀ x ∈ (conditionalSnd ((pmfProd p₁ p₁).map fun x ↦ (x.1 + x.2, x)) w).support,
          x.1 + x.2 = w := fun x hx ↦
        eq_of_mem_support_conditionalSnd_map (pmfProd p₁ p₁) (fun x ↦ x.1 + x.2) hw hx
      have hsupp2 : ∀ y ∈ (conditionalSnd ((pmfProd p₂ p₂).map fun x ↦ (x.1 + x.2, x)) w').support,
          y.1 + y.2 = w' := fun y hy ↦
        eq_of_mem_support_conditionalSnd_map (pmfProd p₂ p₂) (fun x ↦ x.1 + x.2) hw' hy
      rw [ruzsaDist_prod_eq_fst_of_sum_const hsupp1 hsupp2]
      have hmap1 : (conditionalSnd ((pmfProd p₁ p₁).map fun x ↦ (x.1 + x.2, x)) w).map Prod.fst =
          conditionalSnd νW₁ w := by
        rw [conditionalSnd_map_snd_comm _ Prod.fst (by rwa [hfst1]), PMF.map_comp]; rfl
      have hmap2 : (conditionalSnd ((pmfProd p₂ p₂).map fun x ↦ (x.1 + x.2, x)) w').map Prod.fst =
          conditionalSnd νW₂ w' := by
        rw [conditionalSnd_map_snd_comm _ Prod.fst (by rwa [hfst2]), PMF.map_comp]; rfl
      rw [hmap1, hmap2]
    have hcmi2 : condMutualInfo ((pmfProd (pmfProd p₁ p₁) (pmfProd p₂ p₂)).map fun z ↦
        ((z.1 + z.2).1 + (z.1 + z.2).2, z.1 + z.2, (z.1.1 + z.1.2, z.2.1 + z.2.2))) = I₂ := by
      let perm : (G × G) × (G × G) → (G × G) × (G × G) := fun ω ↦ ((ω.1.1, ω.2.1), (ω.1.2, ω.2.2))
      have hlaw_perm : μ.map perm = pmfProd (pmfProd p₁ p₁) (pmfProd p₂ p₂) := by
        simp only [μ, perm, pmfProd_eq_bind, PMF.map_bind, PMF.bind_bind, PMF.bind_map,
          PMF.map_comp, Function.comp_def]
        refine congrArg (PMF.bind p₁) (funext fun x₁ ↦ ?_)
        rw [PMF.bind_comm p₂ p₁]
      rw [← hlaw_perm, PMF.map_comp]
      simp only [I₂, Function.comp_def, condMutualInfo_map]
      have hC : (μ.map fun ω ↦ ((perm ω).1 + (perm ω).2).1 + ((perm ω).1 + (perm ω).2).2) =
          μ.map S :=
        congrArg (fun f ↦ μ.map f) (funext fun ω ↦ by
          simp only [perm, S, X₁, X₂, X₁', X₂', Prod.fst_add, Prod.snd_add]; abel)
      have hCA : entropy (μ.map fun ω ↦
          (((perm ω).1 + (perm ω).2).1 + ((perm ω).1 + (perm ω).2).2,
            (perm ω).1 + (perm ω).2)) = entropy (μ.map fun ω ↦ (S ω, U ω)) :=
        entropy_map_eq_of_comp μ (F := fun ω ↦ (S ω, U ω))
          (e := fun su : G × G ↦ (su.1, (su.2, su.1 + su.2)))
          (fun ⟨s₁, u₁⟩ ⟨s₂, u₂⟩ h ↦ by simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.1)
          (fun ω _ ↦ Prod.ext
            (by simp only [perm, S, X₁, X₂, X₁', X₂', Prod.fst_add, Prod.snd_add]; abel)
            (Prod.ext rfl (by
              simp only [perm, S, U, X₁, X₂, X₁', X₂', Prod.snd_add]
              calc ω.2.1 + ω.2.2 = (ω.1.1 + ω.1.1) + (ω.1.2 + ω.1.2) + (ω.2.1 + ω.2.2) := by
                    simp [h2]
                _ = ω.1.1 + ω.1.2 + ω.2.1 + ω.2.2 + (ω.1.1 + ω.1.2) := by abel)))
      have hCB : entropy (μ.map fun ω ↦
          (((perm ω).1 + (perm ω).2).1 + ((perm ω).1 + (perm ω).2).2,
            ((perm ω).1.1 + (perm ω).1.2, (perm ω).2.1 + (perm ω).2.2))) =
          entropy (μ.map fun ω ↦ (S ω, W ω)) :=
        entropy_map_eq_of_comp μ (F := fun ω ↦ (S ω, W ω))
          (e := fun sw : G × G ↦ (sw.1, (sw.2, sw.1 + sw.2)))
          (fun ⟨s₁, w₁⟩ ⟨s₂, w₂⟩ h ↦ by simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.1)
          (fun ω _ ↦ Prod.ext
            (by simp only [perm, S, X₁, X₂, X₁', X₂', Prod.fst_add, Prod.snd_add]; abel)
            (Prod.ext rfl (by
              simp only [perm, S, W, X₁, X₂, X₁', X₂']
              calc ω.1.2 + ω.2.2 = (ω.1.1 + ω.1.1) + (ω.2.1 + ω.2.1) + (ω.1.2 + ω.2.2) := by
                    simp [h2]
                _ = ω.1.1 + ω.1.2 + ω.2.1 + ω.2.2 + (ω.1.1 + ω.2.1) := by abel)))
      have hCAB : entropy (μ.map fun ω ↦
          (((perm ω).1 + (perm ω).2).1 + ((perm ω).1 + (perm ω).2).2,
            (perm ω).1 + (perm ω).2,
            ((perm ω).1.1 + (perm ω).1.2, (perm ω).2.1 + (perm ω).2.2))) =
          entropy (μ.map fun ω ↦ (S ω, U ω, W ω)) :=
        entropy_map_eq_of_comp μ (F := fun ω ↦ (S ω, U ω, W ω))
          (e := fun suw : G × G × G ↦ (suw.1, (suw.2.1, suw.1 + suw.2.1),
            (suw.2.2, suw.1 + suw.2.2)))
          (fun ⟨s₁, u₁, w₁⟩ ⟨s₂, u₂, w₂⟩ h ↦ by
            simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (Prod.ext h.2.1.1 h.2.2.1))
          (fun ω _ ↦ Prod.ext
            (by simp only [perm, S, X₁, X₂, X₁', X₂', Prod.fst_add, Prod.snd_add]; abel)
            (Prod.ext
              (Prod.ext rfl (by
                simp only [perm, S, U, X₁, X₂, X₁', X₂', Prod.snd_add]
                calc ω.2.1 + ω.2.2 = (ω.1.1 + ω.1.1) + (ω.1.2 + ω.1.2) + (ω.2.1 + ω.2.2) := by
                      simp [h2]
                  _ = ω.1.1 + ω.1.2 + ω.2.1 + ω.2.2 + (ω.1.1 + ω.1.2) := by abel))
              (Prod.ext rfl (by
                simp only [perm, S, W, X₁, X₂, X₁', X₂']
                calc ω.1.2 + ω.2.2 = (ω.1.1 + ω.1.1) + (ω.2.1 + ω.2.1) + (ω.1.2 + ω.2.2) := by
                      simp [h2]
                  _ = ω.1.1 + ω.1.2 + ω.2.1 + ω.2.2 + (ω.1.1 + ω.2.1) := by abel))))
      change entropy (μ.map fun ω ↦ (((perm ω).1 + (perm ω).2).1 + ((perm ω).1 + (perm ω).2).2,
          (perm ω).1 + (perm ω).2)) +
        entropy (μ.map fun ω ↦ (((perm ω).1 + (perm ω).2).1 + ((perm ω).1 + (perm ω).2).2,
          ((perm ω).1.1 + (perm ω).1.2, (perm ω).2.1 + (perm ω).2.2))) -
        entropy (μ.map fun ω ↦ (((perm ω).1 + (perm ω).2).1 + ((perm ω).1 + (perm ω).2).2,
          (perm ω).1 + (perm ω).2,
          ((perm ω).1.1 + (perm ω).1.2, (perm ω).2.1 + (perm ω).2.2))) -
        entropy (μ.map fun ω ↦ ((perm ω).1 + (perm ω).2).1 + ((perm ω).1 + (perm ω).2).2) = _
      rw [hCA, hCB, hCAB, hC]
    rw [hLHS, hcond_eq, hcmi2] at hfib
    exact hfib.symm
  have hI₂_le : I₂ ≤ η * (D₁ + D₂) := by
    have hdW_ge : k - dW ≤ η * ((D₁ + D₂) / 2) := by
      have hm := hmin (pmfConv p₁ p₁) (pmfConv p₂ p₂)
      have hb1 := ruzsaDist_conv_sub_le h2 p₀ p₁ p₁
      have hb2 := ruzsaDist_conv_sub_le h2 q₀ p₂ p₂
      have hsum_b : (ruzsaDist p₀ (pmfConv p₁ p₁) - ruzsaDist p₀ p₁) +
          (ruzsaDist q₀ (pmfConv p₂ p₂) - ruzsaDist q₀ p₂) ≤ (D₁ + D₂) / 2 := by
        have hD_val : (D₁ + D₂) / 2 = (entropy (pmfConv p₁ p₁) - entropy p₁) / 2 +
            (entropy (pmfConv p₂ p₂) - entropy p₂) / 2 := by
          simp only [D₁, D₂, ruzsaDist_eq_sub]; ring
        linarith
      nlinarith
    have hcondW_ge : k - condRuzsaDist νW₁ νW₂ ≤ η * ((D₁ + D₂) / 2) := by
      have hm := hmin_avg
        (fun ww' ↦ ((νW₁.map Prod.fst) ww'.1).toReal * ((νW₂.map Prod.fst) ww'.2).toReal)
        (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (by rw [Fintype.sum_prod_type]; dsimp only; rw [← Finset.sum_mul_sum, sum_toReal,
          sum_toReal, mul_one])
        (fun ww' ↦ conditionalSnd νW₁ ww'.1) (fun ww' ↦ conditionalSnd νW₂ ww'.2)
      have hsum_c : (∑ ww' : G × G, ((νW₁.map Prod.fst) ww'.1).toReal *
          ((νW₂.map Prod.fst) ww'.2).toReal *
          ruzsaDist (conditionalSnd νW₁ ww'.1) (conditionalSnd νW₂ ww'.2)) =
          condRuzsaDist νW₁ νW₂ := by rw [Fintype.sum_prod_type]; rfl
      have hsum_1 : (∑ ww' : G × G, ((νW₁.map Prod.fst) ww'.1).toReal *
          ((νW₂.map Prod.fst) ww'.2).toReal * ruzsaDist p₀ (conditionalSnd νW₁ ww'.1)) =
          ∑ w : G, ((νW₁.map Prod.fst) w).toReal * ruzsaDist p₀ (conditionalSnd νW₁ w) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        have : (∑ w' : G, ((νW₁.map Prod.fst) w).toReal * ((νW₂.map Prod.fst) w').toReal *
            ruzsaDist p₀ (conditionalSnd νW₁ w)) =
            (((νW₁.map Prod.fst) w).toReal * ruzsaDist p₀ (conditionalSnd νW₁ w)) *
              ∑ w' : G, ((νW₂.map Prod.fst) w').toReal := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w' _ ↦ by ring
        rw [this, sum_toReal, mul_one]
      have hsum_2 : (∑ ww' : G × G, ((νW₁.map Prod.fst) ww'.1).toReal *
          ((νW₂.map Prod.fst) ww'.2).toReal * ruzsaDist q₀ (conditionalSnd νW₂ ww'.2)) =
          ∑ w' : G, ((νW₂.map Prod.fst) w').toReal * ruzsaDist q₀ (conditionalSnd νW₂ w') := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun w' _ ↦ ?_
        have : (∑ w : G, ((νW₁.map Prod.fst) w).toReal * ((νW₂.map Prod.fst) w').toReal *
            ruzsaDist q₀ (conditionalSnd νW₂ w')) =
            (∑ w : G, ((νW₁.map Prod.fst) w).toReal) *
              (((νW₂.map Prod.fst) w').toReal * ruzsaDist q₀ (conditionalSnd νW₂ w')) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun w _ ↦ by ring
        rw [this, sum_toReal, one_mul]
      rw [hsum_c, hsum_1, hsum_2] at hm
      have ha1 := condRuzsaDist_sub_le p₀ νW₁
      have ha2 := condRuzsaDist_sub_le q₀ νW₂
      have hsnd1 : νW₁.map Prod.snd = p₁ := by rw [PMF.map_comp]; exact pmfProd_map_fst p₁ p₁
      have hsnd2 : νW₂.map Prod.snd = p₂ := by rw [PMF.map_comp]; exact pmfProd_map_fst p₂ p₂
      have hmi1 : mutualInfo νW₁ = D₁ := by
        rw [mutualInfo_eq_sub_entropies, hsnd1]
        have hfst : νW₁.map Prod.fst = pmfConv p₁ p₁ := by rw [PMF.map_comp]; rfl
        have hinj : Function.Injective (fun x : G × G ↦ (x.1 + x.2, x.1)) := by
          rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h; simp only [Prod.mk.injEq] at h
          exact Prod.ext h.2 (add_left_cancel (h.2 ▸ h.1))
        rw [hfst, entropy_map_of_injective _ hinj, entropy_pmfProd]
        simp only [D₁, ruzsaDist_eq_sub]; ring
      have hmi2 : mutualInfo νW₂ = D₂ := by
        rw [mutualInfo_eq_sub_entropies, hsnd2]
        have hfst : νW₂.map Prod.fst = pmfConv p₂ p₂ := by rw [PMF.map_comp]; rfl
        have hinj : Function.Injective (fun x : G × G ↦ (x.1 + x.2, x.1)) := by
          rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h; simp only [Prod.mk.injEq] at h
          exact Prod.ext h.2 (add_left_cancel (h.2 ▸ h.1))
        rw [hfst, entropy_map_of_injective _ hinj, entropy_pmfProd]
        simp only [D₂, ruzsaDist_eq_sub]; ring
      rw [hsnd1, hmi1] at ha1; rw [hsnd2, hmi2] at ha2
      nlinarith
    linarith
  have hI₂_key : (1 - η) * I₂ ≤ 2 * η * k - η * I₁ := by nlinarith [hI₂_le, hI_diff]
  -- Step 3 (Entropic BSG on `(U, V)` given `S`, averaged over `s ~ S`):
  -- define the joint law `J` of `((S, W'), (U, V))` and show `sharedCondRuzsaDist J ≤ I₁ + 2 I₂`.
  let J : PMF ((G × G) × (G × G)) := μ.map fun ω ↦ ((S ω, W' ω), (U ω, V ω))
  have hJ_fst : J.map Prod.fst = μ.map fun ω ↦ (S ω, W' ω) := by rw [PMF.map_comp]; rfl
  have hUV_eq_W' : ∀ ω, U ω + V ω = W' ω := fun ω ↦ by
    simp only [U, V, W', X₁, X₂, X₂']
    calc ω.1.1 + ω.1.2 + (ω.1.1 + ω.2.2) = (ω.1.1 + ω.1.1) + (ω.1.2 + ω.2.2) := by abel
      _ = ω.1.2 + ω.2.2 := by rw [h2, zero_add]
  have hbsg_avg : sharedCondRuzsaDist J ≤ I₁ + 2 * I₂ := by
    let μSUV : PMF (G × (G × G)) := μ.map fun ω ↦ (S ω, U ω, V ω)
    have hμSUV_fst : μSUV.map Prod.fst = μ.map S := by rw [PMF.map_comp]; rfl
    let νs : G → PMF (G × G) := conditionalSnd μSUV
    -- For each `s`, apply `entropic_bsg` to `νs s`.
    have hbsg_s : ∀ s : G, sharedCondRuzsaDist ((νs s).map fun uv ↦ (uv.1 + uv.2, uv)) ≤
        3 * mutualInfo (νs s) + 2 * entropy ((νs s).map fun uv ↦ uv.1 + uv.2) -
          entropy ((νs s).map Prod.fst) - entropy ((νs s).map Prod.snd) :=
      fun s ↦ entropic_bsg h2 (νs s)
    -- Weight by `((μ.map S) s).toReal` and sum over `s : G`.
    have havg := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_left (hbsg_s s) (ENNReal.toReal_nonneg (a := (μ.map S) s))
    -- Identify the LHS average with `sharedCondRuzsaDist J`.
    have hLHS_eq : (∑ s : G, ((μ.map S) s).toReal *
        sharedCondRuzsaDist ((νs s).map fun uv ↦ (uv.1 + uv.2, uv))) = sharedCondRuzsaDist J := by
      simp only [sharedCondRuzsaDist_eq_sum, hJ_fst, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w' _ ↦ ?_
      have hmarg_w' : ((μ.map S) s) * (((νs s).map fun uv ↦ (uv.1 + uv.2, uv)).map Prod.fst) w' =
          (μ.map fun ω ↦ (S ω, W' ω)) (s, w') := by
        rw [PMF.map_comp]
        have hcomp : ((νs s).map (Prod.fst ∘ fun uv : G × G ↦ (uv.1 + uv.2, uv))) w' =
            ∑' uv : G × G, if w' = uv.1 + uv.2 then νs s uv else 0 := by rw [PMF.map_apply]; rfl
        rw [hcomp, ← ENNReal.tsum_mul_left]
        have hterm : ∀ uv : G × G, (μ.map S) s * (if w' = uv.1 + uv.2 then νs s uv else 0) =
            if w' = uv.1 + uv.2 then μSUV (s, uv) else 0 := fun uv ↦ by
          by_cases h : w' = uv.1 + uv.2
          · simp only [h, ↓reduceIte]
            have hm := marginal_mul_conditionalSnd μSUV s uv
            rwa [hμSUV_fst] at hm
          · simp [h]
        simp_rw [hterm]
        have h1 : (μ.map fun ω ↦ (S ω, W' ω)) (s, w') =
            (μSUV.map fun t ↦ (t.1, t.2.1 + t.2.2)) (s, w') := by
          rw [PMF.map_comp]
          exact congrFun (congrArg DFunLike.coe (congrArg (fun f ↦ μ.map f) (funext fun ω ↦ by
            simp only [Function.comp_apply, hUV_eq_W']))) (s, w')
        rw [h1]
        symm
        rw [PMF.map_apply, tsum_prod', tsum_eq_single s]
        · refine tsum_congr fun uv ↦ by simp
        · intro s' hs'; refine tsum_eq_zero_iff.mpr fun uv ↦ by simp [Ne.symm hs']
      rw [← mul_assoc, ← ENNReal.toReal_mul, hmarg_w']
      by_cases hsw : (μ.map fun ω ↦ (S ω, W' ω)) (s, w') = 0
      · simp [hsw]
      · congr 1
        have hcond_eq : conditionalSnd ((νs s).map fun uv ↦ (uv.1 + uv.2, uv)) w' =
            conditionalSnd J (s, w') := by
          have hs_ne : (μ.map S) s ≠ 0 := fun h0 ↦ by
            rw [h0, zero_mul] at hmarg_w'; exact hsw hmarg_w'.symm
          have hpos1 : w' ∈ (((νs s).map fun uv ↦ (uv.1 + uv.2, uv)).map Prod.fst).support := by
            rw [PMF.mem_support_iff]; intro h0
            rw [h0, mul_zero] at hmarg_w'; exact hsw hmarg_w'.symm
          have hpos2 : (s, w') ∈ (J.map Prod.fst).support := by
            rw [hJ_fst, PMF.mem_support_iff]; exact hsw
          ext uv
          rw [conditionalSnd_apply _ _ hpos1, conditionalSnd_apply _ _ hpos2, hJ_fst, ← hmarg_w']
          have hnum : (μ.map S) s * ((νs s).map fun x ↦ (x.1 + x.2, x)) (w', uv) =
              J ((s, w'), uv) := by
            have hL : ((νs s).map fun x ↦ (x.1 + x.2, x)) (w', uv) =
                if w' = uv.1 + uv.2 then νs s uv else 0 := by
              rw [PMF.map_apply, tsum_eq_single uv]
              · simp
              · intro x hx; simp [Ne.symm hx]
            have hR : J ((s, w'), uv) = if w' = uv.1 + uv.2 then μSUV (s, uv) else 0 := by
              have hJeq : J = μSUV.map fun t ↦ ((t.1, t.2.1 + t.2.2), t.2) := by
                rw [PMF.map_comp]
                exact congrArg (fun f ↦ μ.map f) (funext fun ω ↦ by
                  simp only [Function.comp_apply, hUV_eq_W'])
              rw [hJeq, PMF.map_apply, tsum_prod', tsum_eq_single s]
              · rw [tsum_eq_single uv]
                · simp
                · intro x hx; simp [Ne.symm hx]
              · intro s' hs'; refine tsum_eq_zero_iff.mpr fun x ↦ by simp [Ne.symm hs']
            rw [hL, hR]
            by_cases h : w' = uv.1 + uv.2
            · simp only [h, ↓reduceIte]
              have hm := marginal_mul_conditionalSnd μSUV s uv
              rwa [hμSUV_fst] at hm
            · simp [h]
          rw [← hnum, ENNReal.mul_div_mul_left _ _ hs_ne (PMF.apply_ne_top _ _)]
        rw [hcond_eq]
    -- Identify the RHS averages via conditional entropy identities.
    have havg_UV : (∑ s : G, ((μ.map S) s).toReal * entropy (νs s)) =
        entropy (μ.map fun ω ↦ (S ω, U ω, V ω)) - entropy (μ.map S) := by
      have hce := conditionalEntropy_eq_sum μSUV
      rw [hμSUV_fst] at hce
      rw [← hce, conditionalEntropy, hμSUV_fst]
    have havg_U : (∑ s : G, ((μ.map S) s).toReal * entropy ((νs s).map Prod.fst)) =
        entropy (μ.map fun ω ↦ (S ω, U ω)) - entropy (μ.map S) := by
      have hce := conditionalEntropy_eq_sum (μ.map fun ω ↦ (S ω, U ω))
      have hfst : (μ.map fun ω ↦ (S ω, U ω)).map Prod.fst = μ.map S := by rw [PMF.map_comp]; rfl
      rw [hfst] at hce
      have heq : (∑ s : G, ((μ.map S) s).toReal * entropy ((νs s).map Prod.fst)) =
          ∑ s : G, ((μ.map S) s).toReal *
            entropy (conditionalSnd (μ.map fun ω ↦ (S ω, U ω)) s) := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        by_cases hs : (μ.map S) s = 0
        · simp [hs]
        · congr 2
          rw [conditionalSnd_map_snd_comm μSUV Prod.fst (by rwa [hμSUV_fst]), PMF.map_comp]; rfl
      rw [heq, ← hce, conditionalEntropy, hfst]
    have havg_V : (∑ s : G, ((μ.map S) s).toReal * entropy ((νs s).map Prod.snd)) =
        entropy (μ.map fun ω ↦ (S ω, V ω)) - entropy (μ.map S) := by
      have hce := conditionalEntropy_eq_sum (μ.map fun ω ↦ (S ω, V ω))
      have hfst : (μ.map fun ω ↦ (S ω, V ω)).map Prod.fst = μ.map S := by rw [PMF.map_comp]; rfl
      rw [hfst] at hce
      have heq : (∑ s : G, ((μ.map S) s).toReal * entropy ((νs s).map Prod.snd)) =
          ∑ s : G, ((μ.map S) s).toReal *
            entropy (conditionalSnd (μ.map fun ω ↦ (S ω, V ω)) s) := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        by_cases hs : (μ.map S) s = 0
        · simp [hs]
        · congr 2
          rw [conditionalSnd_map_snd_comm μSUV Prod.snd (by rwa [hμSUV_fst]), PMF.map_comp]; rfl
      rw [heq, ← hce, conditionalEntropy, hfst]
    have havg_W' : (∑ s : G, ((μ.map S) s).toReal * entropy ((νs s).map fun uv ↦ uv.1 + uv.2)) =
        entropy (μ.map fun ω ↦ (S ω, W' ω)) - entropy (μ.map S) := by
      have hce := conditionalEntropy_eq_sum (μ.map fun ω ↦ (S ω, W' ω))
      have hfst : (μ.map fun ω ↦ (S ω, W' ω)).map Prod.fst = μ.map S := by rw [PMF.map_comp]; rfl
      rw [hfst] at hce
      have heq : (∑ s : G, ((μ.map S) s).toReal * entropy ((νs s).map fun uv ↦ uv.1 + uv.2)) =
          ∑ s : G, ((μ.map S) s).toReal *
            entropy (conditionalSnd (μ.map fun ω ↦ (S ω, W' ω)) s) := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        by_cases hs : (μ.map S) s = 0
        · simp [hs]
        · congr 2
          rw [conditionalSnd_map_snd_comm μSUV (fun uv ↦ uv.1 + uv.2) (by rwa [hμSUV_fst]),
            PMF.map_comp]
          congr 1
          exact congrArg (fun f ↦ μ.map f) (funext fun ω ↦ by
            simp only [Function.comp_apply, hUV_eq_W'])
      rw [heq, ← hce, conditionalEntropy, hfst]
    have hRHS_eq : (∑ s : G, ((μ.map S) s).toReal *
        (3 * mutualInfo (νs s) + 2 * entropy ((νs s).map fun uv ↦ uv.1 + uv.2) -
          entropy ((νs s).map Prod.fst) - entropy ((νs s).map Prod.snd))) = I₁ + 2 * I₂ := by
      have hterm : ∀ s : G, ((μ.map S) s).toReal *
          (3 * mutualInfo (νs s) + 2 * entropy ((νs s).map fun uv ↦ uv.1 + uv.2) -
            entropy ((νs s).map Prod.fst) - entropy ((νs s).map Prod.snd)) =
          2 * (((μ.map S) s).toReal * entropy ((νs s).map Prod.fst)) +
            2 * (((μ.map S) s).toReal * entropy ((νs s).map Prod.snd)) -
            3 * (((μ.map S) s).toReal * entropy (νs s)) +
            2 * (((μ.map S) s).toReal * entropy ((νs s).map fun uv ↦ uv.1 + uv.2)) := fun s ↦ by
        rw [mutualInfo_eq_sub_entropies]; ring
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [havg_U, havg_V, havg_UV, havg_W', hSU, hSV, hSW']
      have hI1_val : I₁ = 4 * entropy (pmfConv p₁ p₂) -
          entropy (μ.map fun ω ↦ (S ω, U ω, V ω)) - entropy (μ.map S) := by
        simp only [I₁, condMutualInfo_map, hSU, hSV]; ring
      have hI2_val : I₂ = 2 * entropy (pmfConv p₁ p₂) + entropy (pmfConv p₁ p₁) +
          entropy (pmfConv p₂ p₂) - entropy (μ.map fun ω ↦ (S ω, U ω, V ω)) -
          entropy (μ.map S) := by
        simp only [I₂, condMutualInfo_map, hSU, hSW, hSUV_eq_SUW]; ring
      linarith
    linarith
  -- Step 4: Bound the penalty `P` two ways and average them.
  let P : ℝ :=
    ((∑ sw' : G × G, ((J.map Prod.fst) sw').toReal *
        ruzsaDist p₀ ((conditionalSnd J sw').map Prod.fst)) - ruzsaDist p₀ p₁) +
    ((∑ sw' : G × G, ((J.map Prod.fst) sw').toReal *
        ruzsaDist q₀ ((conditionalSnd J sw').map Prod.snd)) - ruzsaDist q₀ p₂)
  have hmin_J : k - sharedCondRuzsaDist J ≤ η * P := by
    have hm := hmin_avg
      (fun sw' ↦ ((J.map Prod.fst) sw').toReal)
      (fun _ ↦ ENNReal.toReal_nonneg) (sum_toReal _)
      (fun sw' ↦ (conditionalSnd J sw').map Prod.fst)
      (fun sw' ↦ (conditionalSnd J sw').map Prod.snd)
    exact hm
  -- Identify `(conditionalSnd J sw').map Prod.fst` and `.map Prod.snd` with conditionals of
  -- `((S, W'), U)` and `((S, W'), V)`.
  have hcond_U : ∀ sw' : G × G, (J.map Prod.fst) sw' ≠ 0 →
      (conditionalSnd J sw').map Prod.fst =
        conditionalSnd (μ.map fun ω ↦ ((S ω, W' ω), U ω)) sw' := fun sw' hne ↦ by
    rw [conditionalSnd_map_snd_comm J Prod.fst hne, PMF.map_comp]; rfl
  have hcond_V : ∀ sw' : G × G, (J.map Prod.fst) sw' ≠ 0 →
      (conditionalSnd J sw').map Prod.snd =
        conditionalSnd (μ.map fun ω ↦ ((S ω, W' ω), V ω)) sw' := fun sw' hne ↦ by
    rw [conditionalSnd_map_snd_comm J Prod.snd hne, PMF.map_comp]; rfl
  -- Bound 1 on `P`: `P ≤ k + dU + I₂`.
  have hP_bound1 : P ≤ k + dU + I₂ := by
    let JU : PMF ((G × G) × G) := μ.map fun ω ↦ ((S ω, W' ω), U ω)
    let JV : PMF ((G × G) × G) := μ.map fun ω ↦ ((S ω, W' ω), V ω)
    have hJU_fst : JU.map Prod.fst = J.map Prod.fst := by rw [hJ_fst, PMF.map_comp]; rfl
    have hJV_fst : JV.map Prod.fst = J.map Prod.fst := by rw [hJ_fst, PMF.map_comp]; rfl
    have hJU_snd : JU.map Prod.snd = pmfConv p₁ p₂ := by rw [PMF.map_comp]; exact hlaw_U
    have hJV_snd : JV.map Prod.snd = pmfConv p₁ p₂ := by rw [PMF.map_comp]; exact hlaw_V
    have hsumU : (∑ sw' : G × G, ((J.map Prod.fst) sw').toReal *
        ruzsaDist p₀ ((conditionalSnd J sw').map Prod.fst)) =
        ∑ sw' : G × G, ((JU.map Prod.fst) sw').toReal * ruzsaDist p₀ (conditionalSnd JU sw') := by
      rw [hJU_fst]
      refine Finset.sum_congr rfl fun sw' _ ↦ ?_
      by_cases h : (J.map Prod.fst) sw' = 0
      · simp [h]
      · rw [hcond_U sw' h]
    have hsumV : (∑ sw' : G × G, ((J.map Prod.fst) sw').toReal *
        ruzsaDist q₀ ((conditionalSnd J sw').map Prod.snd)) =
        ∑ sw' : G × G, ((JV.map Prod.fst) sw').toReal * ruzsaDist q₀ (conditionalSnd JV sw') := by
      rw [hJV_fst]
      refine Finset.sum_congr rfl fun sw' _ ↦ ?_
      by_cases h : (J.map Prod.fst) sw' = 0
      · simp [h]
      · rw [hcond_V sw' h]
    have haU := condRuzsaDist_sub_le p₀ JU
    have haV := condRuzsaDist_sub_le q₀ JV
    rw [hJU_snd] at haU; rw [hJV_snd] at haV
    have hbU := ruzsaDist_conv_sub_le h2 p₀ p₁ p₂
    have hbV := ruzsaDist_conv_sub_le h2 q₀ p₂ p₁
    rw [pmfConv_comm p₂ p₁] at hbV
    -- Compute `mutualInfo JU = mutualInfo JV = dU + I₂`.
    have hJU_ent : entropy JU = entropy (μ.map fun ω ↦ (S ω, U ω, V ω)) :=
      entropy_map_eq_of_comp μ (F := fun ω ↦ (S ω, U ω, V ω))
        (e := fun suv : G × G × G ↦ ((suv.1, suv.2.1 + suv.2.2), suv.2.1))
        (fun ⟨s₁, u₁, v₁⟩ ⟨s₂, u₂, v₂⟩ h ↦ by
          simp only [Prod.mk.injEq] at h
          exact Prod.ext h.1.1 (Prod.ext h.2 (add_left_cancel (h.2 ▸ h.1.2))))
        (fun ω _ ↦ by simp only [hUV_eq_W'])
    have hJV_ent : entropy JV = entropy (μ.map fun ω ↦ (S ω, U ω, V ω)) :=
      entropy_map_eq_of_comp μ (F := fun ω ↦ (S ω, U ω, V ω))
        (e := fun suv : G × G × G ↦ ((suv.1, suv.2.1 + suv.2.2), suv.2.2))
        (fun ⟨s₁, u₁, v₁⟩ ⟨s₂, u₂, v₂⟩ h ↦ by
          simp only [Prod.mk.injEq] at h
          exact Prod.ext h.1.1 (Prod.ext (add_right_cancel (h.2 ▸ h.1.2)) h.2))
        (fun ω _ ↦ by simp only [hUV_eq_W'])
    have hmi_JU : mutualInfo JU = dU + I₂ := by
      rw [mutualInfo_eq_sub_entropies, hJU_fst, hJ_fst, hJU_snd, hSW', hJU_ent]
      have hI2_val : I₂ = 2 * entropy (pmfConv p₁ p₂) + entropy (pmfConv p₁ p₁) +
          entropy (pmfConv p₂ p₂) - entropy (μ.map fun ω ↦ (S ω, U ω, V ω)) -
          entropy (μ.map S) := by
        simp only [I₂, condMutualInfo_map, hSU, hSW, hSUV_eq_SUW]; ring
      have hdU_val : dU = entropy (μ.map S) - entropy (pmfConv p₁ p₂) := by
        simp only [dU, ruzsaDist_eq_sub, ← hlaw_S_U]; ring
      linarith
    have hmi_JV : mutualInfo JV = dU + I₂ := by
      rw [mutualInfo_eq_sub_entropies, hJV_fst, hJ_fst, hJV_snd, hSW', hJV_ent]
      have hI2_val : I₂ = 2 * entropy (pmfConv p₁ p₂) + entropy (pmfConv p₁ p₁) +
          entropy (pmfConv p₂ p₂) - entropy (μ.map fun ω ↦ (S ω, U ω, V ω)) -
          entropy (μ.map S) := by
        simp only [I₂, condMutualInfo_map, hSU, hSW, hSUV_eq_SUW]; ring
      have hdU_val : dU = entropy (μ.map S) - entropy (pmfConv p₁ p₂) := by
        simp only [dU, ruzsaDist_eq_sub, ← hlaw_S_U]; ring
      linarith
    have hk_eq : (entropy (pmfConv p₁ p₂) - entropy p₁) / 2 +
        (entropy (pmfConv p₁ p₂) - entropy p₂) / 2 = k := by
      simp only [k, ruzsaDist_eq_sub]; ring
    simp only [P, hsumU, hsumV]
    linarith
  -- Bound 2 on `P`: reindex `(S, W') ↔ (W, W')` via `tau_min_p_bound2`.
  have hP_bound2 : P ≤ condRuzsaDist νW₁ νW₂ + (D₁ + D₂) / 2 :=
    tau_min_p_bound2 h2 p₀ q₀ p₁ p₂
  -- Average Bound 1 and Bound 2: `P ≤ 2k + (I₂ - I₁)/2`.
  have hP_avg : P ≤ 2 * k + (I₂ - I₁) / 2 := by
    linarith [hP_bound1, hP_bound2, hfib2, hkdU_eq, hI_diff]
  -- Step 5: Algebraic contradiction if `k > 0`!
  have hk_nn : 0 ≤ k := ruzsaDist_nonneg p₁ p₂
  by_contra hk_ne
  have hk_pos : 0 < k := lt_of_le_of_ne hk_nn (Ne.symm hk_ne)
  have h1mη_pos : 0 < 1 - η := by linarith
  have h2m7η_pos : 0 < 2 - 7 * η := by linarith
  have hbase : k ≤ I₁ + 2 * I₂ + η * (2 * k + (I₂ - I₁) / 2) := by
    have hηP : η * P ≤ η * (2 * k + (I₂ - I₁) / 2) := mul_le_mul_of_nonneg_left hP_avg hη0.le
    linarith only [hmin_J, hbsg_avg, hηP]
  have hmul : 2 * (1 - η) * k ≤
      (2 - η) * (1 - η) * I₁ + (4 + η) * ((1 - η) * I₂) + 4 * η * (1 - η) * k := by
    have h1 := mul_le_mul_of_nonneg_left hbase (by linarith only [h1mη_pos] : 0 ≤ 2 * (1 - η))
    have hR : 2 * (1 - η) * (I₁ + 2 * I₂ + η * (2 * k + (I₂ - I₁) / 2)) =
        (2 - η) * (1 - η) * I₁ + (4 + η) * ((1 - η) * I₂) + 4 * η * (1 - η) * k := by ring
    linarith only [h1, hR]
  have hstep1 : 2 * (1 - η) * k ≤
      (2 - η) * (1 - η) * I₁ + (4 + η) * (2 * η * k - η * I₁) + 4 * η * (1 - η) * k := by
    have h1 := mul_le_mul_of_nonneg_left hI₂_key (by linarith only [hη0] : 0 ≤ 4 + η)
    linarith only [hmul, h1]
  have hstep2 : 2 * (1 - η) * k ≤ (2 - 7 * η) * I₁ + (12 * η - 2 * η ^ 2) * k := by
    have hR : (2 - η) * (1 - η) * I₁ + (4 + η) * (2 * η * k - η * I₁) + 4 * η * (1 - η) * k =
        (2 - 7 * η) * I₁ + (12 * η - 2 * η ^ 2) * k := by ring
    linarith only [hstep1, hR]
  have hstep3 : 2 * (1 - η) * k ≤ (2 - 7 * η) * (2 * η * k) + (12 * η - 2 * η ^ 2) * k := by
    have h1 := mul_le_mul_of_nonneg_left hI₁_le h2m7η_pos.le
    linarith only [hstep2, h1]
  have hstep4 : 2 * (1 - η) * k ≤ 16 * η * (1 - η) * k := by
    have hR : (2 - 7 * η) * (2 * η * k) + (12 * η - 2 * η ^ 2) * k =
        16 * η * (1 - η) * k := by ring
    linarith only [hstep3, hR]
  have hfinal : k ≤ 8 * η * k := by
    have hdiff : 0 ≤ 2 * (1 - η) * (8 * η * k - k) := by
      have hE : 2 * (1 - η) * (8 * η * k - k) = 16 * η * (1 - η) * k - 2 * (1 - η) * k := by ring
      linarith only [hstep4, hE]
    have hpos2 : 0 < 2 * (1 - η) := by linarith only [h1mη_pos]
    have hnn : 0 ≤ 8 * η * k - k := nonneg_of_mul_nonneg_right hdiff hpos2
    linarith only [hnn]
  have hlt : 8 * η * k < 1 * k := mul_lt_mul_of_pos_right (by linarith only [hη8]) hk_pos
  linarith only [hfinal, hlt]

/-- **Entropic Polynomial Freiman–Ruzsa theorem** (Gowers–Green–Manners–Tao 2023/2024): for any
distributions `p₀, q₀` on a finite elementary abelian `2`-group `G`, there exists a subgroup
`H ≤ G` with `d[p₀; U_H] + d[q₀; U_H] ≤ 10 d[p₀; q₀]`. -/
theorem entropic_pfr {G : Type*} [Finite G] [AddCommGroup G]
    (h2 : ∀ x : G, x + x = 0) (p₀ q₀ : PMF G) :
    ∃ H : AddSubgroup G,
      ruzsaDist p₀ (uniformSubgroupPMF H) + ruzsaDist q₀ (uniformSubgroupPMF H) ≤
        10 * ruzsaDist p₀ q₀ := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hη_bound : ∀ η : ℝ, 0 < η → η < 1 / 8 →
      ∃ H : AddSubgroup G,
        ruzsaDist p₀ (uniformSubgroupPMF H) + ruzsaDist q₀ (uniformSubgroupPMF H) ≤
          (η⁻¹ + 2) * ruzsaDist p₀ q₀ := by
    intro η hη0 hη8
    obtain ⟨p₁, p₂, hmin⟩ := exists_tau_minimizer p₀ q₀ η
    have hd0 : ruzsaDist p₁ p₂ = 0 :=
      ruzsaDist_eq_zero_of_tau_minimizer h2 p₀ q₀ p₁ p₂ hη0 hη8 hmin
    obtain ⟨H, a, b, hp₁, hp₂⟩ := exists_addSubgroup_of_ruzsaDist_eq_zero h2 hd0
    refine ⟨H, ?_⟩
    have hcomp := hmin q₀ p₀
    rw [hd0, zero_add, ruzsaDist_comm q₀ p₀] at hcomp
    have h1 : ruzsaDist p₀ p₁ = ruzsaDist p₀ (uniformSubgroupPMF H) := by
      rw [hp₁]
      have hs := ruzsaDist_map_add_const p₀ (uniformSubgroupPMF H) 0 a
      have hp0 : p₀.map (· + 0) = p₀ := by
        rw [show (fun x : G ↦ x + 0) = id from funext add_zero, PMF.map_id]
      rwa [hp0] at hs
    have h2' : ruzsaDist q₀ p₂ = ruzsaDist q₀ (uniformSubgroupPMF H) := by
      rw [hp₂]
      have hs := ruzsaDist_map_add_const q₀ (uniformSubgroupPMF H) 0 b
      have hq0 : q₀.map (· + 0) = q₀ := by
        rw [show (fun x : G ↦ x + 0) = id from funext add_zero, PMF.map_id]
      rwa [hq0] at hs
    rw [h1, h2'] at hcomp
    have hmul : η * (ruzsaDist p₀ (uniformSubgroupPMF H) +
        ruzsaDist q₀ (uniformSubgroupPMF H)) ≤ (1 + 2 * η) * ruzsaDist p₀ q₀ := by
      linarith
    have hinv : 0 < η⁻¹ := inv_pos.mpr hη0
    have hfin := mul_le_mul_of_nonneg_left hmul hinv.le
    have hηne : η ≠ 0 := hη0.ne'
    have hL : η⁻¹ * (η * (ruzsaDist p₀ (uniformSubgroupPMF H) +
        ruzsaDist q₀ (uniformSubgroupPMF H))) =
        ruzsaDist p₀ (uniformSubgroupPMF H) + ruzsaDist q₀ (uniformSubgroupPMF H) := by
      field_simp [hηne]
    have hR : η⁻¹ * ((1 + 2 * η) * ruzsaDist p₀ q₀) = (η⁻¹ + 2) * ruzsaDist p₀ q₀ := by
      field_simp [hηne]
    linarith
  have : Finite (AddSubgroup G) :=
    Finite.of_injective (fun H : AddSubgroup G ↦ (H : Set G)) SetLike.coe_injective
  let _ : Fintype (AddSubgroup G) := Fintype.ofFinite (AddSubgroup G)
  let f : AddSubgroup G → ℝ :=
    fun H ↦ ruzsaDist p₀ (uniformSubgroupPMF H) + ruzsaDist q₀ (uniformSubgroupPMF H)
  obtain ⟨H₀, _, hH₀_min⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (AddSubgroup G)) f ⟨⊥, Finset.mem_univ _⟩
  refine ⟨H₀, ?_⟩
  by_contra hgt
  push Not at hgt
  have hd_nn : 0 ≤ ruzsaDist p₀ q₀ := ruzsaDist_nonneg p₀ q₀
  rcases eq_or_lt_of_le hd_nn with hd0 | hd_pos
  · obtain ⟨H, hH⟩ := hη_bound (1 / 16) (by norm_num) (by norm_num)
    have hle := hH₀_min H (Finset.mem_univ H)
    rw [← hd0, mul_zero] at hH hgt
    linarith
  · let ε : ℝ := (f H₀ - 10 * ruzsaDist p₀ q₀) / (2 * ruzsaDist p₀ q₀)
    have hε_pos : 0 < ε := div_pos (by linarith) (by linarith)
    let η : ℝ := (8 + ε)⁻¹
    have hη0 : 0 < η := inv_pos.mpr (by linarith)
    have hη8 : η < 1 / 8 := by
      rw [one_div]
      exact inv_strictAnti₀ (by norm_num) (by linarith)
    obtain ⟨H, hH⟩ := hη_bound η hη0 hη8
    have hle := hH₀_min H (Finset.mem_univ H)
    have hinv_eq : η⁻¹ = 8 + ε := inv_inv (8 + ε)
    have hε_mul : ε * ruzsaDist p₀ q₀ = (f H₀ - 10 * ruzsaDist p₀ q₀) / 2 := by
      dsimp only [ε]
      field_simp [hd_pos.ne']
    rw [hinv_eq] at hH
    linarith

end EntropicPFR

end Papers.arxiv_2410_21811
