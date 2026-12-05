module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Pollyceno, Anubhav Chaturvedi,
   Chithra Raj, Pedro R. Dieguez, Marcin Pawłowski, "Security of device-independent quantum key
   distribution via monogamy relations from multipartite information causality",
   arXiv:2405.20115 (v1), https://arxiv.org/abs/2405.20115, DOI:
   https://doi.org/10.1103/jnng-m87v. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20115.Defs
public import Papers.arxiv_2405_20115.MultipartiteIC
public import Papers.arxiv_2405_20115.Protocols

/-!
# Instantiation of Multipartite Information Causality on Classical Local Correlations

Constructs the joint hidden-variable probability space across both receiver rounds $j \in \{0, 1\}$
for any classical local tripartite correlation (`IsLocalTripartiteCorr`), verifies all standing
causal-DAG input-independence, binary symmetric channel Markov-shielding, and channel-capacity
hypotheses of `multipartiteIC_perSender`, and deduces `PerSenderProtocolIC` on `tripartiteRACPMF`
under standard Lean axioms.

## Main declarations

- `perSenderProtocolIC_of_isLocalTripartiteCorr`: every classical local tripartite correlation
  satisfies `PerSenderProtocolIC`.
- `perSenderProtocolIC_extraBox3`: `extraBox3` satisfies `PerSenderProtocolIC`.
- `perSenderProtocolIC_whiteNoise3`: tripartite uniform white noise `isotropicBox3 0 0` satisfies
  `PerSenderProtocolIC`.

## Source correspondence

From `main.tex` (`arXiv:2405.20115v1`, L187–195, L228–232, and
Supplementary Material `\label{ap1:two}`, `\label{ap1:six}`):
- Connects the abstract multipartite $\mathcal{IC}$ theorem `multipartiteIC_perSender` to the
  concrete tripartite $(N = 3, n = 2)$ random access code protocol `tripartiteRACPMF`.
-/

public section

namespace Papers.arxiv_2405_20115

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory InformationTheory

section LocalProtocolIC

private lemma ennreal_eq_of_toReal_eq_loc {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞)
    (h : a.toReal = b.toReal) : a = b := (ENNReal.toReal_eq_toReal_iff' ha hb).mp h

private lemma toReal_pmf_map_apply_loc {Ω β : Type*} [Fintype Ω] [DecidableEq β]
    (p : PMF Ω) (f : Ω → β) (y : β) :
    (p.map f y).toReal = ∑ s : Ω, if f s = y then (p s).toReal else 0 := by
  rw [PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum fun s _ ↦ by split_ifs <;> simp [PMF.apply_ne_top]]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  split_ifs <;> simp_all [eq_comm]

private lemma toReal_sum_pmf_eq_one {α : Type*} [Fintype α] (p : PMF α) :
    (∑ a : α, (p a).toReal) = 1 := by
  have h1 : ∑' a : α, p a = 1 := p.tsum_coe
  rw [tsum_fintype] at h1
  rw [← ENNReal.toReal_sum (fun a _ ↦ PMF.apply_ne_top p a), h1, ENNReal.toReal_one]

private lemma pmf_map_eq_zero_of_ne_loc {α β : Type*} (q : PMF α) (f : α → β)
    (y : β) (hne : ∀ a, y ≠ f a) : q.map f y = 0 := by
  classical
  rw [PMF.map_apply, show (fun a ↦ if y = f a then q a else 0) = fun _ ↦ 0 from
    funext fun a ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hne a), tsum_zero]

private lemma pmf_bind_eq_zero_of_eq_zero_loc {α β : Type*} (q : PMF α) (f : α → PMF β) (z : β)
    (h : ∀ a, f a z = 0) : (q.bind f) z = 0 := by rw [PMF.bind_apply]; simp [h]

private lemma indepFun_of_pmf_map_const_left {Ω α β : Type*} [Finite Ω] [MeasurableSpace Ω]
    [Finite α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (q : PMF Ω) (U : Ω → α) (V : Ω → β) (hU : Measurable U) (hV : Measurable V)
    (φ : β → ℝ) (hmap : ∀ u v, (q.map (fun ω ↦ (U ω, V ω)) (u, v)).toReal = φ v) :
    U ⟂ᵢ[q.toMeasure] V := by
  classical
  let _ : Fintype Ω := Fintype.ofFinite Ω
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype β := Fintype.ofFinite β
  rw [indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hV.aemeasurable]
  have hcard_ne : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hV_real : ∀ v : β, (q.map V v).toReal = (Fintype.card α : ℝ) * φ v := fun v ↦ by
    have hcomp : q.map V = (q.map fun ω ↦ (U ω, V ω)).map Prod.snd := by
      rw [PMF.map_comp]; rfl
    rw [hcomp, toReal_pmf_map_apply_loc, Fintype.sum_prod_type]
    have hrow : ∀ u : α,
        (∑ v' : β, if v' = v then (q.map (fun ω ↦ (U ω, V ω)) (u, v')).toReal else 0) = φ v :=
      fun u ↦ by simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hmap u v]
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsum_φ : (∑ v : β, φ v) = 1 / (Fintype.card α : ℝ) := by
    have h1 : (∑ v : β, (q.map V v).toReal) = 1 := toReal_sum_pmf_eq_one (q.map V)
    simp_rw [hV_real, ← Finset.mul_sum] at h1
    rw [eq_div_iff hcard_ne, mul_comm]; exact h1
  have hU_real : ∀ u : α, (q.map U u).toReal = 1 / (Fintype.card α : ℝ) := fun u ↦ by
    have hcomp : q.map U = (q.map fun ω ↦ (U ω, V ω)).map Prod.fst := by
      rw [PMF.map_comp]; rfl
    rw [hcomp, toReal_pmf_map_apply_loc, Fintype.sum_prod_type]
    have hcol : ∀ u' : α,
        (∑ v : β, if u' = u then (q.map (fun ω ↦ (U ω, V ω)) (u', v)).toReal else 0) =
        if u' = u then ∑ v : β, φ v else 0 := fun u' ↦ by
      split_ifs <;> [simp_rw [hmap u']; simp]
    simp_rw [hcol]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hsum_φ]
  rw [PMF.toMeasure_map (fun ω ↦ (U ω, V ω)) q (hU.prodMk hV),
    PMF.toMeasure_map U q hU, PMF.toMeasure_map V q hV]
  refine Measure.ext_of_singleton fun ⟨u, v⟩ ↦ ?_
  rw [← Set.singleton_prod_singleton, Measure.prod_prod, Set.singleton_prod_singleton,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  refine ennreal_eq_of_toReal_eq_loc (PMF.apply_ne_top _ _)
    (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)) ?_
  rw [ENNReal.toReal_mul, hmap u v, hU_real u, hV_real v]
  field_simp [hcard_ne]

private lemma mul_log_div_scale (κ p : ℝ) :
    (κ * p) * Real.log (p / (κ * p)) = p * (κ * Real.log (1 / κ)) := by
  by_cases hp : p = 0
  · simp [hp]
  · by_cases hκ : κ = 0
    · simp [hκ]
    · rw [show p / (κ * p) = 1 / κ by field_simp [hp]]; ring

private lemma condMutualInfoBits_eq_zero_of_pmf_factor {Ω α β γ : Type*} [Finite Ω]
    [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    [Fintype γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (q : PMF Ω) (U : Ω → α) (V : Ω → β) (Z : Ω → γ)
    (hU : Measurable U) (hV : Measurable V) (hZ : Measurable Z)
    (κ : γ → α → ℝ) (ψ : β → γ → ℝ) (hκ1 : ∀ z, ∑ a : α, κ z a = 1)
    (hfac : ∀ a b z, (q.map (fun ω ↦ (U ω, (V ω, Z ω))) (a, (b, z))).toReal = κ z a * ψ b z) :
    condMutualInfoBits U V Z q.toMeasure = 0 := by
  classical
  let _ : Fintype Ω := Fintype.ofFinite Ω
  have hchain := condMutualInfoBits_chain (P := q.toMeasure) hU.aemeasurable hV.aemeasurable
    hZ.aemeasurable
  rw [mutualInfoBits_eq_sub_cond hU.aemeasurable (hV.prodMk hZ).aemeasurable,
    mutualInfoBits_eq_sub_cond hU.aemeasurable hZ.aemeasurable] at hchain
  suffices hce : condEntropyRVReal U (fun ω ↦ (V ω, Z ω)) q.toMeasure =
      condEntropyRVReal U Z q.toMeasure by
    rw [condEntropyBits_def, condEntropyBits_def, hce] at hchain; linarith
  rw [condEntropyRVReal_def, condEntropyRVReal_def]
  change condEntropyReal (q.toMeasure.map fun ω ↦ (U ω, (V ω, Z ω))) =
    condEntropyReal (q.toMeasure.map fun ω ↦ (U ω, Z ω))
  rw [condEntropyReal_def, condEntropyReal_def]
  set ρ₁ := q.toMeasure.map fun ω ↦ (U ω, (V ω, Z ω))
  set ρ₂ := q.toMeasure.map fun ω ↦ (U ω, Z ω)
  have hρ₁ : ∀ a b z, ρ₁.real {(a, (b, z))} = κ z a * ψ b z := fun a b z ↦ by
    rw [Measure.real, show ρ₁ = (q.map fun ω ↦ (U ω, (V ω, Z ω))).toMeasure from
      PMF.toMeasure_map (fun ω ↦ (U ω, (V ω, Z ω))) q (hU.prodMk (hV.prodMk hZ)),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), hfac]
  have hsnd₁ : ∀ b z, ρ₁.snd.real {(b, z)} = ψ b z := fun b z ↦ by
    have hm : ρ₁.snd = ((q.map fun ω ↦ (U ω, (V ω, Z ω))).map Prod.snd).toMeasure := by
      rw [show ρ₁ = q.toMeasure.map fun ω ↦ (U ω, (V ω, Z ω)) from rfl,
        Measure.snd_map_prodMk₀ hU.aemeasurable (hV.prodMk hZ).aemeasurable,
        PMF.toMeasure_map (fun ω ↦ (V ω, Z ω)) q (hV.prodMk hZ), PMF.map_comp]; rfl
    rw [hm, Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      toReal_pmf_map_apply_loc, Fintype.sum_prod_type]
    have hcol : ∀ a : α,
        (∑ w : β × γ, if w = (b, z) then
          (q.map (fun ω ↦ (U ω, (V ω, Z ω))) (a, w)).toReal else 0) = κ z a * ψ b z :=
      fun a ↦ by simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hfac]
    simp_rw [hcol, ← Finset.sum_mul, hκ1 z, one_mul]
  have hρ₂ : ∀ a z, ρ₂.real {(a, z)} = κ z a * (∑ b : β, ψ b z) := fun a z ↦ by
    have hcomp : q.map (fun ω ↦ (U ω, Z ω)) =
        (q.map fun ω ↦ (U ω, (V ω, Z ω))).map (fun w ↦ (w.1, w.2.2)) := by
      rw [PMF.map_comp]; rfl
    rw [Measure.real, show ρ₂ = (q.map fun ω ↦ (U ω, Z ω)).toMeasure from
      PMF.toMeasure_map (fun ω ↦ (U ω, Z ω)) q (hU.prodMk hZ),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      hcomp, toReal_pmf_map_apply_loc, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have houter : ∀ a' : α,
        (∑ b : β, ∑ z' : γ, if (a', z') = (a, z) then
          (q.map (fun ω ↦ (U ω, (V ω, Z ω))) (a', (b, z'))).toReal else 0) =
        if a' = a then ∑ b : β, κ z a * ψ b z else 0 := fun a' ↦ by
      by_cases ha : a' = a
      · subst ha; simp only [Prod.mk.injEq, true_and, ↓reduceIte]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hfac]
      · simp [Prod.mk.injEq, ha]
    simp_rw [houter]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
  have hsnd₂ : ∀ z, ρ₂.snd.real {z} = ∑ b : β, ψ b z := fun z ↦ by
    have hm : ρ₂.snd = ((q.map fun ω ↦ (U ω, Z ω)).map Prod.snd).toMeasure := by
      rw [show ρ₂ = q.toMeasure.map fun ω ↦ (U ω, Z ω) from rfl,
        Measure.snd_map_prodMk₀ hU.aemeasurable hZ.aemeasurable,
        PMF.toMeasure_map Z q hZ, PMF.map_comp]; rfl
    have hρ₂_pmf : ∀ a z', (q.map (fun ω ↦ (U ω, Z ω)) (a, z')).toReal =
        κ z' a * ∑ b : β, ψ b z' := fun a z' ↦ by
      rw [← PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        ← Measure.real, ← PMF.toMeasure_map (fun ω ↦ (U ω, Z ω)) q (hU.prodMk hZ)]
      exact hρ₂ a z'
    rw [hm, Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      toReal_pmf_map_apply_loc, Fintype.sum_prod_type]
    have hcol : ∀ a : α,
        (∑ z' : γ, if z' = z then (q.map (fun ω ↦ (U ω, Z ω)) (a, z')).toReal else 0) =
        κ z a * ∑ b : β, ψ b z :=
      fun a ↦ by simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hρ₂_pmf]
    simp_rw [hcol, ← Finset.sum_mul, hκ1 z, one_mul]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  simp_rw [hρ₁, hsnd₁, hρ₂, hsnd₂, mul_log_div_scale, ← Finset.mul_sum, ← Finset.sum_mul]

private lemma mutualInfoBits_le_infoCapacity_of_pmf_factor {Ω α β : Type*} [Finite Ω]
    [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (q : PMF Ω) (M : Ω → α) (M' : Ω → β) (hM : Measurable M) (hM' : Measurable M')
    (W : DiscreteChannel α β)
    (hfac : ∀ m m', (q.map (fun ω ↦ (M ω, M' ω)) (m, m')).toReal =
      (q.map M m).toReal * (W m m').toReal) :
    mutualInfoBits M' M q.toMeasure ≤ infoCapacity W := by
  let _ : Fintype Ω := Fintype.ofFinite Ω
  rw [mutualInfoBits_comm hM'.aemeasurable hM.aemeasurable, mutualInfoBits_def,
    mutualInfoRV_def, PMF.toMeasure_map (fun ω ↦ (M ω, M' ω)) q (hM.prodMk hM')]
  have hjoint : q.map (fun ω ↦ (M ω, M' ω)) = channelJointPMF (q.map M) W := by
    ext ⟨m, m'⟩
    refine ennreal_eq_of_toReal_eq_loc (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _) ?_
    rw [channelJointPMF_apply, ENNReal.toReal_mul, hfac]
  rw [hjoint, toReal_mutualInfo_channelJointPMF]
  exact channelMutualInfo_le_infoCapacity (q.map M) W

private structure StratBox3 where
  tuple : (Bool × Bool) × (Bool × Bool) × (Bool × Bool)
  deriving DecidableEq

private def stratBox3Equiv : StratBox3 ≃ (Bool × Bool) × (Bool × Bool) × (Bool × Bool) where
  toFun s := s.tuple
  invFun t := ⟨t⟩
  left_inv s := by cases s; rfl
  right_inv _ := rfl

private local instance instFintypeStratBox3 : Fintype StratBox3 :=
  Fintype.ofEquiv _ stratBox3Equiv.symm

private local instance instMeasurableSpaceStratBox3 : MeasurableSpace StratBox3 := ⊤

private local instance instMeasurableSingletonClassStratBox3 :
    MeasurableSingletonClass StratBox3 := ⟨fun _ ↦ trivial⟩

private abbrev LocalRACSample : Type :=
  StratBox3 × ((Bool × Bool) × (Bool × Bool)) × (Bool × Bool)

private def locA' (s : StratBox3) (xp1 : Bool × Bool) : Bool :=
  if xor xp1.1 xp1.2 then s.tuple.1.2 else s.tuple.1.1

private def locA (s : StratBox3) (xp : (Bool × Bool) × (Bool × Bool)) : Bool :=
  locA' s xp.1

private def locB (s : StratBox3) (y : Bool) : Bool :=
  if y then s.tuple.2.1.2 else s.tuple.2.1.1

private def locE' (s : StratBox3) (xp2 : Bool × Bool) : Bool :=
  if xor xp2.1 xp2.2 then s.tuple.2.2.2 else s.tuple.2.2.1

private def locE (s : StratBox3) (xp : (Bool × Bool) × (Bool × Bool)) : Bool :=
  locE' s xp.2

private def locM1' (s : StratBox3) (xp1 : Bool × Bool) : Bool :=
  xor (locA' s xp1) xp1.1

private def locM1 (s : StratBox3) (xp : (Bool × Bool) × (Bool × Bool)) : Bool :=
  locM1' s xp.1

private def locM2' (s : StratBox3) (xp2 : Bool × Bool) : Bool :=
  xor (locE' s xp2) xp2.1

private def locM2 (s : StratBox3) (xp : (Bool × Bool) × (Bool × Bool)) : Bool :=
  locM2' s xp.2

private def locProj (y : Bool) (ω : LocalRACSample) : ProtocolSample3 :=
  (ω.2.1.1, ω.2.1.2, (locA ω.1 ω.2.1, locB ω.1 y, locE ω.1 ω.2.1), ω.2.2)

private lemma bool_det_ite_eq (w_val ε₁ ε₂ : ℝ) (a b e a₀ b₀ e₀ m'1 m'2 x10 z10 : Bool)
    {d1 : Decidable (a₀ = a ∧ b₀ = b ∧ e₀ = e)} {d2 : Decidable (m'1 = xor a₀ x10)}
    {d3 : Decidable (m'2 = xor e₀ z10)} {d4 : Decidable (a = a₀ ∧ b = b₀ ∧ e = e₀)}
    {d5 : Decidable (m'1 = xor a x10)} {d6 : Decidable (m'2 = xor e z10)} :
    (@ite ℝ _ d1
      (w_val * (1 / 16 : ℝ) * (@ite ℝ _ d2 (1 - ε₁) ε₁) * (@ite ℝ _ d3 (1 - ε₂) ε₂)) 0) =
    (1 / 16 : ℝ) * (w_val * @ite ℝ _ d4 1 0) *
      (@ite ℝ _ d5 (1 - ε₁) ε₁) * (@ite ℝ _ d6 (1 - ε₂) ε₂) := by
  by_cases ha : a = a₀
  · subst ha
    by_cases hb : b = b₀
    · subst hb
      by_cases he : e = e₀
      · subst he
        rw [Subsingleton.elim d2 d5, Subsingleton.elim d3 d6]
        simp only [and_self, ↓reduceIte, mul_one]
        ring
      · simp only [he, Ne.symm he, true_and, ↓reduceIte, mul_zero, zero_mul]
    · simp only [hb, Ne.symm hb, true_and, false_and, ↓reduceIte, mul_zero, zero_mul]
  · simp only [ha, Ne.symm ha, false_and, ↓reduceIte, mul_zero, zero_mul]

/-- **Intended-domain instantiation of `multipartiteIC_perSender` on `tripartiteRACPMF`**: every
classical local tripartite correlation (`IsLocalTripartiteCorr p`) admits a joint hidden-variable
realization across both receiver rounds $j \in \{0, 1\}$ satisfying all standing DAG independence,
BSC Markov-shielding, and channel-capacity hypotheses of `multipartiteIC_perSender`, and therefore
satisfies `PerSenderProtocolIC`. -/
theorem perSenderProtocolIC_of_isLocalTripartiteCorr {p : TripartiteCorrelation}
    {hp : IsTripartiteCorr p} (hloc : IsLocalTripartiteCorr p) :
    PerSenderProtocolIC p hp := by
  classical
  rcases hloc with ⟨w, hw0, hw1, hp_eq⟩
  rw [perSenderProtocolIC_iff]
  intro k ε₁ ε₂ hε₁0 hε₁1 hε₂0 hε₂1
  have hw_sum : ∑ s : StratBox3, ENNReal.ofReal (w s.tuple) = 1 := by
    have hw_eq : (∑ s : StratBox3, w s.tuple) = ∑ t, w t := stratBox3Equiv.sum_comp w
    rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ ↦ hw0 s.tuple), hw_eq, hw1, ENNReal.ofReal_one]
  let wPMF : PMF StratBox3 := PMF.ofFintype (fun s ↦ ENNReal.ofReal (w s.tuple)) hw_sum
  let W₁ := binarySymmetricChannel ε₁ hε₁0 hε₁1
  let W₂ := binarySymmetricChannel ε₂ hε₂0 hε₂1
  let Q : PMF LocalRACSample :=
    wPMF.bind fun s ↦
      (PMF.uniformFintype ((Bool × Bool) × (Bool × Bool))).bind fun xp ↦
        (W₁ (locM1 s xp)).bind fun m'1 ↦
          (W₂ (locM2 s xp)).map fun m'2 ↦ (s, xp, (m'1, m'2))
  have hQ_apply : ∀ (s : StratBox3) (xp : (Bool × Bool) × (Bool × Bool)) (m'1 m'2 : Bool),
      (Q (s, xp, (m'1, m'2))).toReal = w s.tuple * (1 / 16 : ℝ) *
        (if m'1 = locM1 s xp then 1 - ε₁ else ε₁) *
        (if m'2 = locM2 s xp then 1 - ε₂ else ε₂) := by
    intro s xp m'1 m'2
    have hpmf : Q (s, xp, (m'1, m'2)) =
        ENNReal.ofReal (w s.tuple) * (16 : ℝ≥0∞)⁻¹ *
          W₁ (locM1 s xp) m'1 * W₂ (locM2 s xp) m'2 := by
      dsimp only [Q]
      rw [PMF.bind_apply, tsum_eq_single s ?_]
      · rw [PMF.ofFintype_apply, PMF.bind_apply, tsum_eq_single xp ?_]
        · rw [PMF.uniformFintype_apply,
            show Fintype.card ((Bool × Bool) × (Bool × Bool)) = 16 by decide, Nat.cast_ofNat,
            PMF.bind_apply, tsum_eq_single m'1 ?_]
          · rw [PMF.map_apply, tsum_eq_single m'2 ?_]
            · simp [mul_assoc]
            · intro m2 hm2
              split_ifs with h
              · exact absurd (congrArg (fun z ↦ z.2.2.2) h).symm hm2
              · rfl
          · exact fun m1 hm1 ↦ by
              rw [pmf_map_eq_zero_of_ne_loc _ _ _ fun m2 h ↦
                hm1 (congrArg (fun z ↦ z.2.2.1) h).symm, mul_zero]
        · exact fun xp' hxp ↦ by
            rw [pmf_bind_eq_zero_of_eq_zero_loc _ _ _ fun m1 ↦
              pmf_map_eq_zero_of_ne_loc _ _ _ fun m2 h ↦ hxp (congrArg (fun z ↦ z.2.1) h).symm,
              mul_zero]
      · exact fun s' hs ↦ by
          rw [pmf_bind_eq_zero_of_eq_zero_loc _ _ _ fun xp' ↦
            pmf_bind_eq_zero_of_eq_zero_loc _ _ _ fun m1 ↦
              pmf_map_eq_zero_of_ne_loc _ _ _ fun m2 h ↦ hs (congrArg Prod.fst h).symm,
            mul_zero]
    rw [hpmf, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (hw0 s.tuple), ENNReal.toReal_inv,
      show (16 : ℝ≥0∞).toReal = 16 by norm_num, one_div,
      toReal_binarySymmetricChannel_apply, toReal_binarySymmetricChannel_apply]
  have hQ_proj : ∀ y : Bool,
      Q.map (locProj y) = tripartiteRACPMF p hp y ε₁ ε₂ hε₁0 hε₁1 hε₂0 hε₂1 := fun y ↦ by
    ext ⟨xp1, xp2, ⟨a, b, e⟩, ⟨m'1, m'2⟩⟩
    refine ennreal_eq_of_toReal_eq_loc (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _) ?_
    rw [toReal_pmf_map_apply_loc, toReal_tripartiteRACPMF_apply, Fintype.sum_prod_type]
    let f_det (t : (Bool × Bool) × (Bool × Bool) × (Bool × Bool)) : ℝ :=
      w t * detTripartiteCorr t.1.1 t.1.2 t.2.1.1 t.2.1.2 t.2.2.1 t.2.2.2
        (xor xp1.1 xp1.2) y (xor xp2.1 xp2.2) a b e
    have hcol : ∀ s : StratBox3,
        (∑ xpmp : ((Bool × Bool) × (Bool × Bool)) × (Bool × Bool),
          if locProj y (s, xpmp) = (xp1, xp2, (a, b, e), (m'1, m'2)) then
            (Q (s, xpmp)).toReal
          else 0) =
        (1 / 16 : ℝ) * f_det s.tuple *
          (if m'1 = xor a xp1.1 then 1 - ε₁ else ε₁) *
          (if m'2 = xor e xp2.1 then 1 - ε₂ else ε₂) := fun s ↦ by
      rw [Finset.sum_eq_single ((xp1, xp2), (m'1, m'2)) ?_ (fun h ↦ absurd (Finset.mem_univ _) h)]
      · dsimp only [f_det]
        rw [hQ_apply]
        have hlm1 : locM1 s (xp1, xp2) = xor (locA' s xp1) xp1.1 := rfl
        have hlm2 : locM2 s (xp1, xp2) = xor (locE' s xp2) xp2.1 := rfl
        have hdet : detTripartiteCorr s.tuple.1.1 s.tuple.1.2 s.tuple.2.1.1 s.tuple.2.1.2
            s.tuple.2.2.1 s.tuple.2.2.2 (xor xp1.1 xp1.2) y (xor xp2.1 xp2.2) a b e =
            if a = locA' s xp1 ∧ b = locB s y ∧ e = locE' s xp2 then 1 else 0 := by
          rw [detTripartiteCorr_apply]; rfl
        rw [hlm1, hlm2, hdet]
        simp only [locProj, Prod.mk.injEq, true_and, and_true, locA, locE]
        exact bool_det_ite_eq (w s.tuple) ε₁ ε₂ a b e (locA' s xp1) (locB s y) (locE' s xp2)
          m'1 m'2 xp1.1 xp2.1
      · rintro ⟨xp, mp⟩ _ hxpmp
        split_ifs with h
        · have hxp : xp = (xp1, xp2) :=
            Prod.ext (congrArg (fun z : ProtocolSample3 ↦ z.1) h)
              (congrArg (fun z : ProtocolSample3 ↦ z.2.1) h)
          have hmp : mp = (m'1, m'2) := congrArg (fun z : ProtocolSample3 ↦ z.2.2.2) h
          exact absurd (Prod.ext hxp hmp) hxpmp
        · rfl
    simp_rw [hcol]
    simp only [pX10_apply, pX11_apply, pX20_apply, pX21_apply, pA_apply, pB_apply, pE_apply,
      pM'1_apply, pM'2_apply]
    have hf_sum : p (xor xp1.1 xp1.2) y (xor xp2.1 xp2.2) a b e =
        ∑ s : StratBox3, f_det s.tuple := by
      rw [hp_eq (xor xp1.1 xp1.2) y (xor xp2.1 xp2.2) a b e]
      exact (stratBox3Equiv.sum_comp f_det).symm
    rw [hf_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ ↦ by
      by_cases hm1 : m'1 = xor a xp1.1 <;> by_cases hm2 : m'2 = xor e xp2.1 <;>
        simp [hm1, hm2]
  let X (s_idx i : Fin 2) (ω : LocalRACSample) : Bool :=
    if s_idx = 0 then (if i = 0 then ω.2.1.1.1 else ω.2.1.1.2)
    else (if i = 0 then ω.2.1.2.1 else ω.2.1.2.2)
  let M (s_idx : Fin 2) (ω : LocalRACSample) : Bool :=
    if s_idx = 0 then locM1 ω.1 ω.2.1 else locM2 ω.1 ω.2.1
  let M' (s_idx : Fin 2) (ω : LocalRACSample) : Bool :=
    if s_idx = 0 then ω.2.2.1 else ω.2.2.2
  let c (ω : LocalRACSample) : Bool × Bool := ω.1.tuple.2.1
  let g (i : Fin 2) (mc : (Fin 2 → Bool) × (Bool × Bool)) : Bool :=
    xor (xor (mc.1 0) (mc.1 1)) (if roundInput i then mc.2.2 else mc.2.1)
  have hbsc_sum : ∀ (ε : ℝ) (u : Bool),
      (∑ m' : Bool, if m' = u then 1 - ε else ε) = 1 := fun ε u ↦ by
    cases u <;> simp
  have hk_cases : k = 0 ∨ k = 1 := by fin_cases k <;> simp
  have hind : (fun ω i ↦ X k i ω) ⟂ᵢ[Q.toMeasure]
      (fun ω ↦ ((fun s : {s // s ≠ k} ↦ fun i ↦ X s.1 i ω),
        (fun s : {s // s ≠ k} ↦ M' s.1 ω), c ω)) := by
    rcases hk_cases with rfl | rfl
    · let W₀ (s : StratBox3) (xp2 : Bool × Bool) (m'2 : Bool) :
          ({s : Fin 2 // s ≠ 0} → Fin 2 → Bool) ×
            ({s : Fin 2 // s ≠ 0} → Bool) × (Bool × Bool) :=
        ((fun _ i ↦ if i = 0 then xp2.1 else xp2.2), (fun _ ↦ m'2), s.tuple.2.1)
      refine indepFun_of_pmf_map_const_left Q _ _ Measurable.of_discrete Measurable.of_discrete
        (fun v ↦ ∑ s : StratBox3, ∑ xp2 : Bool × Bool, ∑ m'2 : Bool,
          if W₀ s xp2 m'2 = v then
            w s.tuple * (1 / 16 : ℝ) * (if m'2 = locM2' s xp2 then 1 - ε₂ else ε₂)
          else 0)
        fun u v ↦ ?_
      rw [toReal_pmf_map_apply_loc, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (u 0, u 1) ?_ (fun h ↦ absurd (Finset.mem_univ _) h)]
      · refine Finset.sum_congr rfl fun xp2 _ ↦ ?_
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun m'2 _ ↦ ?_
        have hcond : ∀ m'1 : Bool,
            (((fun i ↦ X 0 i (s, ((u 0, u 1), xp2), (m'1, m'2))),
              ((fun hs : {s : Fin 2 // s ≠ 0} ↦
                  fun i ↦ X hs.1 i (s, ((u 0, u 1), xp2), (m'1, m'2))),
                (fun hs : {s : Fin 2 // s ≠ 0} ↦ M' hs.1 (s, ((u 0, u 1), xp2), (m'1, m'2))),
                c (s, ((u 0, u 1), xp2), (m'1, m'2)))) = (u, v)) ↔
              W₀ s xp2 m'2 = v := fun m'1 ↦ by
          rw [Prod.mk.injEq]
          have hu0 : (fun i : Fin 2 ↦ X 0 i (s, ((u 0, u 1), xp2), (m'1, m'2))) = u := by
            funext i; fin_cases i <;> rfl
          have hw0' :
              (((fun hs : {s : Fin 2 // s ≠ 0} ↦
                  fun i ↦ X hs.1 i (s, ((u 0, u 1), xp2), (m'1, m'2))),
                (fun hs : {s : Fin 2 // s ≠ 0} ↦ M' hs.1 (s, ((u 0, u 1), xp2), (m'1, m'2))),
                c (s, ((u 0, u 1), xp2), (m'1, m'2))) = W₀ s xp2 m'2) := by
            ext1 <;> [funext ⟨hs, hne⟩ i; ext1 <;> [funext ⟨hs, hne⟩; rfl]] <;>
              (have hs1 : hs = 1 := by fin_cases hs <;> [exact absurd rfl hne; rfl]
               subst hs1; rfl)
          rw [hu0, hw0']; simp
        simp_rw [hcond, hQ_apply]
        by_cases hv : W₀ s xp2 m'2 = v
        · simp only [hv, ↓reduceIte]
          have hloc2 : locM2 s ((u 0, u 1), xp2) = locM2' s xp2 := rfl
          simp_rw [hloc2]
          by_cases hm2 : m'2 = locM2' s xp2
          · simp only [hm2, ↓reduceIte]
            have hpull : (∑ m'1 : Bool,
                w s.tuple * (1 / 16 : ℝ) *
                  (if m'1 = locM1 s ((u 0, u 1), xp2) then 1 - ε₁ else ε₁) * (1 - ε₂)) =
                w s.tuple * (1 / 16 : ℝ) * (1 - ε₂) *
                  (∑ m'1 : Bool, if m'1 = locM1 s ((u 0, u 1), xp2) then 1 - ε₁ else ε₁) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
            rw [hpull, hbsc_sum, mul_one]
          · simp only [hm2, ↓reduceIte]
            have hpull : (∑ m'1 : Bool,
                w s.tuple * (1 / 16 : ℝ) *
                  (if m'1 = locM1 s ((u 0, u 1), xp2) then 1 - ε₁ else ε₁) * ε₂) =
                w s.tuple * (1 / 16 : ℝ) * ε₂ *
                  (∑ m'1 : Bool, if m'1 = locM1 s ((u 0, u 1), xp2) then 1 - ε₁ else ε₁) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
            rw [hpull, hbsc_sum, mul_one]
        · simp [hv]
      · intro xp1 _ hxp1
        refine Finset.sum_eq_zero fun xp2 _ ↦ Finset.sum_eq_zero fun mp _ ↦ ?_
        split_ifs with h
        · have hu := congrArg Prod.fst h
          exact absurd (Prod.ext (congrFun hu 0) (congrFun hu 1)) hxp1
        · rfl
    · let W₁' (s : StratBox3) (xp1 : Bool × Bool) (m'1 : Bool) :
          ({s : Fin 2 // s ≠ 1} → Fin 2 → Bool) ×
            ({s : Fin 2 // s ≠ 1} → Bool) × (Bool × Bool) :=
        ((fun _ i ↦ if i = 0 then xp1.1 else xp1.2), (fun _ ↦ m'1), s.tuple.2.1)
      refine indepFun_of_pmf_map_const_left Q _ _ Measurable.of_discrete Measurable.of_discrete
        (fun v ↦ ∑ s : StratBox3, ∑ xp1 : Bool × Bool, ∑ m'1 : Bool,
          if W₁' s xp1 m'1 = v then
            w s.tuple * (1 / 16 : ℝ) * (if m'1 = locM1' s xp1 then 1 - ε₁ else ε₁)
          else 0)
        fun u v ↦ ?_
      rw [toReal_pmf_map_apply_loc, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun xp1 _ ↦ ?_
      rw [Finset.sum_eq_single (u 0, u 1) ?_ (fun h ↦ absurd (Finset.mem_univ _) h)]
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun m'1 _ ↦ ?_
        have hcond : ∀ m'2 : Bool,
            (((fun i ↦ X 1 i (s, (xp1, (u 0, u 1)), (m'1, m'2))),
              ((fun hs : {s : Fin 2 // s ≠ 1} ↦
                  fun i ↦ X hs.1 i (s, (xp1, (u 0, u 1)), (m'1, m'2))),
                (fun hs : {s : Fin 2 // s ≠ 1} ↦ M' hs.1 (s, (xp1, (u 0, u 1)), (m'1, m'2))),
                c (s, (xp1, (u 0, u 1)), (m'1, m'2)))) = (u, v)) ↔
              W₁' s xp1 m'1 = v := fun m'2 ↦ by
          rw [Prod.mk.injEq]
          have hu1 : (fun i : Fin 2 ↦ X 1 i (s, (xp1, (u 0, u 1)), (m'1, m'2))) = u := by
            funext i; fin_cases i <;> rfl
          have hw1' :
              (((fun hs : {s : Fin 2 // s ≠ 1} ↦
                  fun i ↦ X hs.1 i (s, (xp1, (u 0, u 1)), (m'1, m'2))),
                (fun hs : {s : Fin 2 // s ≠ 1} ↦ M' hs.1 (s, (xp1, (u 0, u 1)), (m'1, m'2))),
                c (s, (xp1, (u 0, u 1)), (m'1, m'2))) = W₁' s xp1 m'1) := by
            ext1 <;> [funext ⟨hs, hne⟩ i; ext1 <;> [funext ⟨hs, hne⟩; rfl]] <;>
              (have hs0 : hs = 0 := by fin_cases hs <;> [rfl; exact absurd rfl hne]
               subst hs0; rfl)
          rw [hu1, hw1']; simp
        simp_rw [hcond, hQ_apply]
        by_cases hv : W₁' s xp1 m'1 = v
        · simp only [hv, ↓reduceIte]
          have hloc1 : locM1 s (xp1, (u 0, u 1)) = locM1' s xp1 := rfl
          simp_rw [hloc1]
          by_cases hm1 : m'1 = locM1' s xp1 <;>
            simp only [hm1, ↓reduceIte, ← Finset.mul_sum, hbsc_sum, mul_one]
        · simp [hv]
      · intro xp2 _ hxp2
        refine Finset.sum_eq_zero fun mp _ ↦ ?_
        split_ifs with h
        · have hu := congrArg Prod.fst h
          exact absurd (Prod.ext (congrFun hu 0) (congrFun hu 1)) hxp2
        · rfl
  have hshield : condMutualInfoBits (M' k)
      (fun ω ↦ ((fun s i ↦ X s i ω), (fun s : {s // s ≠ k} ↦ M' s.1 ω), c ω)) (M k)
      Q.toMeasure = 0 := by
    rcases hk_cases with rfl | rfl
    · let V₀ (s : StratBox3) (xp : (Bool × Bool) × (Bool × Bool)) (m'2 : Bool) :
          ((Fin 2 → Fin 2 → Bool) × ({s : Fin 2 // s ≠ 0} → Bool) × (Bool × Bool)) × Bool :=
        (((fun s_idx i ↦ X s_idx i (s, xp, (false, m'2))),
          (fun _ ↦ m'2), s.tuple.2.1), locM1 s xp)
      refine condMutualInfoBits_eq_zero_of_pmf_factor Q _ _ _ Measurable.of_discrete
        Measurable.of_discrete Measurable.of_discrete
        (fun z a ↦ if a = z then 1 - ε₁ else ε₁)
        (fun b z ↦ ∑ s : StratBox3, ∑ xp : (Bool × Bool) × (Bool × Bool), ∑ m'2 : Bool,
          if V₀ s xp m'2 = (b, z) then
            w s.tuple * (1 / 16 : ℝ) * (if m'2 = locM2 s xp then 1 - ε₂ else ε₂)
          else 0)
        (fun z ↦ hbsc_sum ε₁ z) fun a b z ↦ ?_
      rw [toReal_pmf_map_apply_loc, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun xp _ ↦ ?_
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      rw [Finset.sum_eq_single a ?_ (fun h ↦ absurd (Finset.mem_univ _) h)]
      · refine Finset.sum_congr rfl fun m'2 _ ↦ ?_
        have hV : ((((fun s_idx i ↦ X s_idx i (s, xp, (a, m'2))),
            (fun hs : {s : Fin 2 // s ≠ 0} ↦ M' hs.1 (s, xp, (a, m'2))),
            c (s, xp, (a, m'2))), M 0 (s, xp, (a, m'2))) = V₀ s xp m'2) := by
          ext1
          · ext1 <;> [rfl; ext1 <;> [funext ⟨hs, hne⟩; rfl]]
            have hs1 : hs = 1 := by fin_cases hs <;> [exact absurd rfl hne; rfl]
            subst hs1; rfl
          · rfl
        have hM'0 : M' 0 (s, xp, (a, m'2)) = a := rfl
        simp only [Prod.mk.injEq, hM'0, hV, true_and, hQ_apply]
        by_cases hv : V₀ s xp m'2 = (b, z)
        · have hz : locM1 s xp = z := congrArg Prod.snd hv
          simp only [hv, ↓reduceIte, hz]; ring
        · simp [hv]
      · intro m'1 _ hm'1
        refine Finset.sum_eq_zero fun m'2 _ ↦ ?_
        split_ifs with h
        · exact absurd (congrArg Prod.fst h) hm'1
        · rfl
    · let V₁ (s : StratBox3) (xp : (Bool × Bool) × (Bool × Bool)) (m'1 : Bool) :
          ((Fin 2 → Fin 2 → Bool) × ({s : Fin 2 // s ≠ 1} → Bool) × (Bool × Bool)) × Bool :=
        (((fun s_idx i ↦ X s_idx i (s, xp, (m'1, false))),
          (fun _ ↦ m'1), s.tuple.2.1), locM2 s xp)
      refine condMutualInfoBits_eq_zero_of_pmf_factor Q _ _ _ Measurable.of_discrete
        Measurable.of_discrete Measurable.of_discrete
        (fun z a ↦ if a = z then 1 - ε₂ else ε₂)
        (fun b z ↦ ∑ s : StratBox3, ∑ xp : (Bool × Bool) × (Bool × Bool), ∑ m'1 : Bool,
          if V₁ s xp m'1 = (b, z) then
            w s.tuple * (1 / 16 : ℝ) * (if m'1 = locM1 s xp then 1 - ε₁ else ε₁)
          else 0)
        (fun z ↦ hbsc_sum ε₂ z) fun a b z ↦ ?_
      rw [toReal_pmf_map_apply_loc, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun xp _ ↦ ?_
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m'1 _ ↦ ?_
      rw [Finset.sum_eq_single a ?_ (fun h ↦ absurd (Finset.mem_univ _) h)]
      · have hV : ((((fun s_idx i ↦ X s_idx i (s, xp, (m'1, a))),
            (fun hs : {s : Fin 2 // s ≠ 1} ↦ M' hs.1 (s, xp, (m'1, a))),
            c (s, xp, (m'1, a))), M 1 (s, xp, (m'1, a))) = V₁ s xp m'1) := by
          ext1
          · ext1 <;> [rfl; ext1 <;> [funext ⟨hs, hne⟩; rfl]]
            have hs0 : hs = 0 := by fin_cases hs <;> [rfl; exact absurd rfl hne]
            subst hs0; rfl
          · rfl
        have hM'1 : M' 1 (s, xp, (m'1, a)) = a := rfl
        simp only [Prod.mk.injEq, hM'1, hV, true_and, hQ_apply]
        by_cases hv : V₁ s xp m'1 = (b, z)
        · have hz : locM2 s xp = z := congrArg Prod.snd hv
          simp only [hv, ↓reduceIte, hz]; ring
        · simp [hv]
      · intro m'2 _ hm'2
        split_ifs with h
        · exact absurd (congrArg Prod.fst h) hm'2
        · rfl
  let Ck : ℝ := if k = 0 then infoCapacity W₁ else infoCapacity W₂
  have hcap : mutualInfoBits (M' k) (M k) Q.toMeasure ≤ Ck := by
    rcases hk_cases with rfl | rfl
    · dsimp only [Ck]; simp only [↓reduceIte]
      refine mutualInfoBits_le_infoCapacity_of_pmf_factor Q (M 0) (M' 0)
        Measurable.of_discrete Measurable.of_discrete W₁ fun m m' ↦ ?_
      rw [toReal_pmf_map_apply_loc, toReal_pmf_map_apply_loc, toReal_binarySymmetricChannel_apply,
        Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      conv_lhs => rw [Fintype.sum_prod_type]
      conv_rhs => arg 1; rw [Fintype.sum_prod_type]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun xp _ ↦ ?_
      conv_lhs => rw [Fintype.sum_prod_type]
      conv_rhs => arg 1; rw [Fintype.sum_prod_type]
      rw [Finset.sum_mul]
      by_cases hm : locM1 s xp = m
      · rw [Finset.sum_eq_single m' ?_ (fun h ↦ absurd (Finset.mem_univ _) h)]
        · conv_rhs =>
            arg 2; ext m'1; rw [Finset.sum_mul]
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m'2 _ ↦ ?_
          have hm0 : ∀ m'1 : Bool, M 0 (s, xp, (m'1, m'2)) = m := fun _ ↦ hm
          have hM'0 : M' 0 (s, xp, (m', m'2)) = m' := rfl
          simp only [hm0, hM'0, ↓reduceIte, hQ_apply, hm]
          have hpull : (∑ m'1 : Bool,
              w s.tuple * (1 / 16 : ℝ) * (if m'1 = m then 1 - ε₁ else ε₁) *
                (if m'2 = locM2 s xp then 1 - ε₂ else ε₂) *
                (if m' = m then 1 - ε₁ else ε₁)) =
              w s.tuple * (1 / 16 : ℝ) * (if m'2 = locM2 s xp then 1 - ε₂ else ε₂) *
                (if m' = m then 1 - ε₁ else ε₁) *
                (∑ m'1 : Bool, if m'1 = m then 1 - ε₁ else ε₁) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hpull, hbsc_sum, mul_one]; ring
        · intro m'1 _ hm'1
          refine Finset.sum_eq_zero fun m'2 _ ↦ ?_
          split_ifs with h
          · exact absurd (congrArg Prod.snd h) hm'1
          · rfl
      · have hm0 : ∀ m'1 m'2 : Bool, M 0 (s, xp, (m'1, m'2)) ≠ m := fun _ _ ↦ hm
        simp [Prod.mk.injEq, hm0]
    · have hk1 : (1 : Fin 2) ≠ 0 := by decide
      dsimp only [Ck]; simp only [hk1, ↓reduceIte]
      refine mutualInfoBits_le_infoCapacity_of_pmf_factor Q (M 1) (M' 1)
        Measurable.of_discrete Measurable.of_discrete W₂ fun m m' ↦ ?_
      rw [toReal_pmf_map_apply_loc, toReal_pmf_map_apply_loc, toReal_binarySymmetricChannel_apply,
        Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      conv_lhs => rw [Fintype.sum_prod_type]
      conv_rhs => arg 1; rw [Fintype.sum_prod_type]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun xp _ ↦ ?_
      conv_lhs => rw [Fintype.sum_prod_type]
      conv_rhs => arg 1; rw [Fintype.sum_prod_type]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m'1 _ ↦ ?_
      by_cases hm : locM2 s xp = m
      · rw [Finset.sum_eq_single m' ?_ (fun h ↦ absurd (Finset.mem_univ _) h)]
        · have hm1 : ∀ m'2 : Bool, M 1 (s, xp, (m'1, m'2)) = m := fun _ ↦ hm
          have hM'1 : M' 1 (s, xp, (m'1, m')) = m' := rfl
          simp only [hm1, hM'1, ↓reduceIte, hQ_apply, hm, ← Finset.mul_sum, hbsc_sum, mul_one]
        · intro m'2 _ hm'2
          split_ifs with h
          · exact absurd (congrArg Prod.snd h) hm'2
          · rfl
      · have hm1 : ∀ m'2 : Bool, M 1 (s, xp, (m'1, m'2)) ≠ m := fun _ h ↦ hm h
        simp [Prod.mk.injEq, hm1]
  have hmain := multipartiteIC_perSender (P := Q.toMeasure) k X M M' c g
    (fun _ _ ↦ Measurable.of_discrete.aemeasurable)
    (fun _ ↦ Measurable.of_discrete.aemeasurable)
    (fun _ ↦ Measurable.of_discrete.aemeasurable)
    Measurable.of_discrete.aemeasurable hind hshield Ck hcap
  dsimp only at hmain
  have hlhs : ∀ j : Fin 2,
      mutualInfoBits (pX k j) (fun s ↦ (pX (1 - k) j s, pM'1 s, pM'2 s, pGuess s))
        (tripartiteRACPMF p hp (roundInput j) ε₁ ε₂ hε₁0 hε₁1 hε₂0 hε₂1).toMeasure ≤
      mutualInfoBits (X k j)
        (fun ω ↦ ((fun s : {s // s ≠ k} ↦ X s.1 j ω), (fun s ↦ M' s ω),
          g j ((fun s ↦ M' s ω), c ω))) Q.toMeasure := fun j ↦ by
    have hmeas : (tripartiteRACPMF p hp (roundInput j) ε₁ ε₂ hε₁0 hε₁1 hε₂0 hε₂1).toMeasure =
        Q.toMeasure.map (locProj (roundInput j)) := by
      rw [← hQ_proj (roundInput j), ← PMF.toMeasure_map _ _ Measurable.of_discrete]
    have hmap_mi : mutualInfoBits (pX k j) (fun s ↦ (pX (1 - k) j s, pM'1 s, pM'2 s, pGuess s))
        (Q.toMeasure.map (locProj (roundInput j))) =
        mutualInfoBits (pX k j ∘ locProj (roundInput j))
          ((fun s ↦ (pX (1 - k) j s, pM'1 s, pM'2 s, pGuess s)) ∘ locProj (roundInput j))
          Q.toMeasure := by
      rw [mutualInfoBits_def, mutualInfoBits_def, mutualInfoRV_def, mutualInfoRV_def,
        Measure.map_map Measurable.of_discrete Measurable.of_discrete]; rfl
    rw [hmeas, hmap_mi]
    have hX_eq : pX k j ∘ locProj (roundInput j) = X k j := by
      funext ω; fin_cases k <;> fin_cases j <;> rfl
    have hk_ne : 1 - k ≠ k := by fin_cases k <;> decide
    let φ : ({s : Fin 2 // s ≠ k} → Bool) × (Fin 2 → Bool) × Bool →
        Bool × Bool × Bool × Bool :=
      fun z ↦ (z.1 ⟨1 - k, hk_ne⟩, z.2.1 0, z.2.1 1, z.2.2)
    have hV_eq : ((fun s ↦ (pX (1 - k) j s, pM'1 s, pM'2 s, pGuess s)) ∘ locProj (roundInput j)) =
        φ ∘ fun ω ↦ ((fun s : {s // s ≠ k} ↦ X s.1 j ω), (fun s ↦ M' s ω),
          g j ((fun s ↦ M' s ω), c ω)) := by
      funext ω; fin_cases k <;> fin_cases j <;> rfl
    rw [hX_eq, hV_eq]
    exact mutualInfoBits_comp_right Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable Measurable.of_discrete
  have hrhs0 : (∑ i : Fin 2, mutualInfoBits
      (fun ω (j : Fin (2 - 1 - i.val)) ↦ X k ⟨i.val + 1 + j.val, by omega⟩ ω) (X k i)
      Q.toMeasure) = 0 := by
    rw [Fin.sum_univ_two]
    have hi1 : mutualInfoBits
        (fun ω (j : Fin (2 - 1 - (1 : Fin 2).val)) ↦
          X k ⟨(1 : Fin 2).val + 1 + j.val, by omega⟩ ω)
        (X k 1) Q.toMeasure = 0 := by
      have hconst : (fun ω (j : Fin 0) ↦ X k ⟨2 + j.val, by omega⟩ ω) = fun _ ↦ default := by
        funext ω j; exact Fin.elim0 j
      exact hconst ▸ mutualInfoBits_const_left default Measurable.of_discrete.aemeasurable
    have hi0 : mutualInfoBits
        (fun ω (j : Fin (2 - 1 - (0 : Fin 2).val)) ↦
          X k ⟨(0 : Fin 2).val + 1 + j.val, by omega⟩ ω)
        (X k 0) Q.toMeasure = 0 := by
      have hle : mutualInfoBits
          (fun ω (j : Fin 1) ↦ X k ⟨1 + j.val, by omega⟩ ω) (X k 0) Q.toMeasure ≤
          mutualInfoBits (X k 1) (X k 0) Q.toMeasure := by
        have hf : (fun ω (j : Fin 1) ↦ X k ⟨1 + j.val, by omega⟩ ω) =
            (fun (b : Bool) (_ : Fin 1) ↦ b) ∘ X k 1 := by
          funext ω j; fin_cases j; rfl
        rw [hf]
        exact mutualInfoBits_comp_left Measurable.of_discrete.aemeasurable
          Measurable.of_discrete.aemeasurable Measurable.of_discrete
      have hmi0 := mutualInfoBits_pX_one_zero_tripartiteRACPMF p hp false ε₁ ε₂
        hε₁0 hε₁1 hε₂0 hε₂1 k
      rw [← hQ_proj false, ← PMF.toMeasure_map (locProj false) Q Measurable.of_discrete,
        mutualInfoBits_def, mutualInfoRV_def,
        Measure.map_map Measurable.of_discrete Measurable.of_discrete] at hmi0
      have heq0 : ((fun ω ↦ (pX k 1 ω, pX k 0 ω)) ∘ locProj false) =
          fun ω ↦ (X k 1 ω, X k 0 ω) := by
        funext ω; fin_cases k <;> rfl
      rw [heq0] at hmi0
      have hmi0' : mutualInfoBits (X k 1) (X k 0) Q.toMeasure = 0 := by
        rw [mutualInfoBits_def, mutualInfoRV_def]; exact hmi0
      exact le_antisymm (hle.trans_eq hmi0') (mutualInfoBits_nonneg _ _ _)
    rw [hi0, hi1, add_zero]
  rw [hrhs0, add_zero] at hmain
  exact (Finset.sum_le_sum fun j _ ↦ hlhs j).trans hmain

/-- `extraBox3` satisfies `PerSenderProtocolIC` (direct corollary of
`perSenderProtocolIC_of_isLocalTripartiteCorr`). -/
theorem perSenderProtocolIC_extraBox3 :
    PerSenderProtocolIC extraBox3 isTripartiteCorr_extraBox3 :=
  perSenderProtocolIC_of_isLocalTripartiteCorr isLocalTripartiteCorr_extraBox3

/-- Tripartite uniform white noise `isotropicBox3 0 0` satisfies `PerSenderProtocolIC` via
`perSenderProtocolIC_of_isLocalTripartiteCorr`. -/
theorem perSenderProtocolIC_whiteNoise3 :
    PerSenderProtocolIC (isotropicBox3 0 0)
      (isTripartiteCorr_isotropicBox3 le_rfl le_rfl (by norm_num)) :=
  perSenderProtocolIC_of_isLocalTripartiteCorr isLocalTripartiteCorr_whiteNoise3

end LocalProtocolIC

end Papers.arxiv_2405_20115

end
