module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jugal Garg, Yixin Tao, László A. Végh,
   "Approximating Competitive Equilibrium by Nash Welfare", arXiv:2402.09994 (v3),
   https://arxiv.org/abs/2402.09994v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2402_09994.NetworkSubgradient

/-!
# Auxiliary Network and Flow Subroutines (`arxiv-2402.09994`, Appendix D)

Residual auxiliary network `Gaux_{f, pi}` (`AuxStep`, `AuxReachable`) and linear programming
attainment and residual-path exclusion for the `Pullback-Flow` (`lem:pullback-flow`) and
`Reroute-Flow` (`lem:reroute-flow`) subroutines.

## Main declarations

- **Auxiliary network**: `AuxStep`, `AuxReachable`.
- **`Pullback-Flow` (`lem:pullback-flow`)**: `IsPullbackOptimal`, `exists_isPullbackOptimal`,
  `not_auxReachable_of_isPullbackOptimal`.
- **`Reroute-Flow` (`lem:reroute-flow`)**: `IsRerouteOptimal`, `exists_isRerouteOptimal`,
  `not_auxReachable_of_isRerouteOptimal`.

## Source correspondence

- `network-utilities.tex`, Appendix D:
  Auxiliary network (lines 80--84), Algorithm 1 & Lemma D.3
  (`\label{lem:pullback-flow}`, lines 88--101), and Algorithm 2 &
  Lemma D.5 (`\label{lem:reroute-flow}`, lines 107--117).

## Formalization notes

- None.
-/

@[expose] public section

open scoped Topology

namespace Papers.arxiv_2402_09994

/-! ### 4. Auxiliary Network, `Pullback-Flow` (Lemma D.3), and `Reroute-Flow` (Lemma D.5) -/
section AuxNetworkAndSubroutines
/-- Directed step `u → v` in the auxiliary network `Eaux_{f, pi}`. -/
def AuxStep {M V E : Type*} (GN : GeneralizedNetwork M V E) (f : E → ℝ) (pi : V → ℝ)
    (u v : V) : Prop := (∃ e : E, GN.net.src e = u ∧ GN.net.dst e = v ∧
    GN.net.gain e * pi v - pi u = 0 ∧ f e < GN.net.cap e) ∨
  (∃ e : E, GN.net.src e = v ∧ GN.net.dst e = u ∧ GN.net.gain e * pi u - pi v = 0 ∧ 0 < f e)
theorem auxStep_def {M V E : Type*} (GN : GeneralizedNetwork M V E) (f : E → ℝ) (pi : V → ℝ)
    (u v : V) : AuxStep GN f pi u v = ((∃ e : E, GN.net.src e = u ∧ GN.net.dst e = v ∧
      GN.net.gain e * pi v - pi u = 0 ∧ f e < GN.net.cap e) ∨ (∃ e : E, GN.net.src e = v ∧
      GN.net.dst e = u ∧ GN.net.gain e * pi u - pi v = 0 ∧ 0 < f e)) := rfl
@[simp, grind =] theorem auxStep_iff {M V E : Type*} (GN : GeneralizedNetwork M V E) (f : E → ℝ)
    (pi : V → ℝ) (u v : V) : AuxStep GN f pi u v ↔ (∃ e : E, GN.net.src e = u ∧
      GN.net.dst e = v ∧ GN.net.gain e * pi v - pi u = 0 ∧ f e < GN.net.cap e) ∨ (∃ e : E,
      GN.net.src e = v ∧ GN.net.dst e = u ∧ GN.net.gain e * pi u - pi v = 0 ∧ 0 < f e) := Iff.rfl
/-- Directed reachability `u →* v` in the auxiliary network `Gaux_{f, pi}`. -/
def AuxReachable {M V E : Type*} (GN : GeneralizedNetwork M V E) (f : E → ℝ) (pi : V → ℝ)
    (u v : V) : Prop := Relation.ReflTransGen (AuxStep GN f pi) u v
theorem auxReachable_def {M V E : Type*} (GN : GeneralizedNetwork M V E) (f : E → ℝ) (pi : V → ℝ)
    (u v : V) : AuxReachable GN f pi u v = Relation.ReflTransGen (AuxStep GN f pi) u v := rfl
section PathPerturb
private def EdgeFit {M V E : Type*} (GN : GeneralizedNetwork M V E)
    (pi : V → ℝ) (f : E → ℝ) : Prop := (∀ e, 0 ≤ f e ∧ f e ≤ GN.net.cap e) ∧
  (∀ e, f e < GN.net.cap e → GN.net.gain e * pi (GN.net.dst e) - pi (GN.net.src e) ≤ 0) ∧
  (∀ e, 0 < f e → 0 ≤ GN.net.gain e * pi (GN.net.dst e) - pi (GN.net.src e))
private lemma EdgeFit.of_fitting {M V E : Type*} [Fintype E] [DecidableEq V]
    {GN : GeneralizedNetwork M V E} {x : M → ℝ} {f : E → ℝ} {pi : V → ℝ}
    (h : IsFittingPair GN x f pi) : EdgeFit GN pi f :=
  ⟨fun e ↦ ⟨h.isFeasible.nonneg e, h.isFeasible.le_cap e⟩,
   fun _ hlt ↦ h.reducedGain_nonpos hlt, fun _ hpos ↦ h.reducedGain_nonneg hpos⟩
private lemma edgeFit_convex {M V E : Type*} {GN : GeneralizedNetwork M V E}
    {pi : V → ℝ} {f₁ f₂ : E → ℝ} {α : ℝ} (h₁ : EdgeFit GN pi f₁) (h₂ : EdgeFit GN pi f₂)
    (hα0 : 0 < α) (hα1 : α < 1) : EdgeFit GN pi (α • f₁ + (1 - α) • f₂) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  refine ⟨fun e ↦ ⟨add_nonneg (mul_nonneg hα0.le (h₁.1 e).1) (mul_nonneg h1α.le (h₂.1 e).1), ?_⟩,
      fun e hlt ↦ ?_, fun e hpos ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [(h₁.1 e).2, (h₂.1 e).2]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hlt
    by_cases h1 : f₁ e < GN.net.cap e
    · exact h₁.2.1 e h1
    · exact h₂.2.1 e (by nlinarith [(h₁.1 e).2])
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hpos
    by_cases h1 : 0 < f₁ e <;> [exact h₁.2.2 e h1; exact h₂.2.2 e (by nlinarith [(h₁.1 e).1])]
private lemma edgeFit_update_of_eq {M V E : Type*} [DecidableEq E]
    {GN : GeneralizedNetwork M V E} {pi : V → ℝ} {f : E → ℝ} (hf : EdgeFit GN pi f)
    {e₀ : E} {a : ℝ} (hrg : GN.net.gain e₀ * pi (GN.net.dst e₀) - pi (GN.net.src e₀) = 0)
    (ha0 : 0 ≤ a) (hac : a ≤ GN.net.cap e₀) : EdgeFit GN pi (Function.update f e₀ a) :=
  ⟨fun e ↦ by by_cases h : e = e₀ <;> simp [h, ha0, hac, hf.1],
   fun e he ↦ by by_cases h : e = e₀ <;> [subst h; skip] <;> simp_all [hf.2.1],
   fun e he ↦ by by_cases h : e = e₀ <;> [subst h; skip] <;> simp_all [hf.2.2]⟩
private lemma netFlow_update {M V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    (GN : GeneralizedNetwork M V E) (f : E → ℝ) (e₀ : E) (a : ℝ) (w : V) :
    GeneralizedFlow.netFlow GN.net (Function.update f e₀ a) w =
      GeneralizedFlow.netFlow GN.net f w +
        (if GN.net.dst e₀ = w then GN.net.gain e₀ * (a - f e₀) else 0) -
        (if GN.net.src e₀ = w then a - f e₀ else 0) := by
  have hupd : Function.update f e₀ a = f + Pi.single e₀ (a - f e₀) := by
    ext e; by_cases he : e = e₀ <;> simp [he]
  have hs : GeneralizedFlow.netFlow GN.net (Pi.single e₀ (a - f e₀)) w =
      (if GN.net.dst e₀ = w then GN.net.gain e₀ * (a - f e₀) else 0) -
        (if GN.net.src e₀ = w then a - f e₀ else 0) := by
    simp only [GeneralizedFlow.netFlow_def]; congr 1
    · rw [Finset.sum_eq_single e₀ _ (fun h ↦ absurd (Finset.mem_univ e₀) h)]
      · by_cases h : GN.net.dst e₀ = w <;> simp [h]
      · intro e _ he; simp [he]
    · rw [Finset.sum_eq_single e₀ _ (fun h ↦ absurd (Finset.mem_univ e₀) h)]
      · by_cases h : GN.net.src e₀ = w <;> simp [h]
      · intro e _ he; simp [he]
  rw [hupd, GeneralizedFlow.netFlow_add, hs]; ring
private lemma exists_step_flow_perturb {M V E : Type*} [Fintype E] [DecidableEq V]
    {GN : GeneralizedNetwork M V E} {pi : V → ℝ} {f : E → ℝ} (hf : EdgeFit GN pi f)
    {u v : V} (huv : u ≠ v) (hstep : AuxStep GN f pi u v) :
    ∃ (f' : E → ℝ) (δu δv : ℝ), 0 < δu ∧ 0 < δv ∧ EdgeFit GN pi f' ∧
      GeneralizedFlow.netFlow GN.net f' u = GeneralizedFlow.netFlow GN.net f u - δu ∧
      GeneralizedFlow.netFlow GN.net f' v = GeneralizedFlow.netFlow GN.net f v + δv ∧
      ∀ w, w ≠ u → w ≠ v →
        GeneralizedFlow.netFlow GN.net f' w = GeneralizedFlow.netFlow GN.net f w := by classical
  rcases hstep with ⟨e₀, hs, hd, hrg, hlt⟩ | ⟨e₀, hs, hd, hrg, hpos⟩
  · refine ⟨Function.update f e₀ (GN.net.cap e₀), GN.net.cap e₀ - f e₀,
      GN.net.gain e₀ * (GN.net.cap e₀ - f e₀), sub_pos.mpr hlt,
      mul_pos (GN.net.gain_pos e₀) (sub_pos.mpr hlt),
      edgeFit_update_of_eq hf (by rw [hs, hd, hrg]) (GN.net.cap_nonneg e₀) le_rfl, ?_, ?_, ?_⟩
    · rw [netFlow_update, hs, hd]; simp [huv.symm]
    · rw [netFlow_update, hs, hd]; simp [huv]
    · intro w hwu hwv; rw [netFlow_update, hs, hd]; simp [hwu.symm, hwv.symm]
  · refine ⟨Function.update f e₀ 0, GN.net.gain e₀ * f e₀, f e₀,
      mul_pos (GN.net.gain_pos e₀) hpos, hpos,
      edgeFit_update_of_eq hf (by rw [hs, hd, hrg]) le_rfl (GN.net.cap_nonneg e₀), ?_, ?_, ?_⟩
    · rw [netFlow_update, hs, hd]; simp [huv.symm, sub_eq_add_neg]
    · rw [netFlow_update, hs, hd]; simp [huv]
    · intro w hwu hwv; rw [netFlow_update, hs, hd]; simp [hwu.symm, hwv.symm]
private lemma exists_path_flow_perturb {M V E : Type*} [Fintype E] [DecidableEq V]
    {GN : GeneralizedNetwork M V E} {pi : V → ℝ} {f : E → ℝ} (hf : EdgeFit GN pi f)
    {a b : V} (hab : a ≠ b) (hreach : AuxReachable GN f pi a b) :
    ∃ (f' : E → ℝ) (δa δb : ℝ), 0 < δa ∧ 0 < δb ∧ EdgeFit GN pi f' ∧
      GeneralizedFlow.netFlow GN.net f' a = GeneralizedFlow.netFlow GN.net f a - δa ∧
      GeneralizedFlow.netFlow GN.net f' b = GeneralizedFlow.netFlow GN.net f b + δb ∧
      ∀ w, w ≠ a → w ≠ b →
        GeneralizedFlow.netFlow GN.net f' w = GeneralizedFlow.netFlow GN.net f w := by
  induction hreach with
  | refl => exact (hab rfl).elim
  | @tail b' b _ h_step ih =>
    by_cases hbb' : b' = b
    · subst hbb'; exact ih hab
    · by_cases hab' : a = b'
      · subst hab'; exact exists_step_flow_perturb hf hab h_step
      · obtain ⟨f₁, δ₁a, δ₁b', hδ₁a, hδ₁b', hf₁, h1a, h1b', h1rest⟩ := ih hab'
        obtain ⟨f₂, δ₂b', δ₂b, hδ₂b', hδ₂b, hf₂, h2b', h2b, h2rest⟩ :=
          exists_step_flow_perturb hf hbb' h_step
        let α : ℝ := δ₂b' / (δ₁b' + δ₂b'); have hden : 0 < δ₁b' + δ₂b' := add_pos hδ₁b' hδ₂b'
        have hα0 : 0 < α := div_pos hδ₂b' hden
        have hα1 : α < 1 := (div_lt_one hden).mpr (by linarith)
        have hbal : α * δ₁b' - (1 - α) * δ₂b' = 0 := by dsimp [α]; field_simp [hden.ne']; ring
        refine ⟨α • f₁ + (1 - α) • f₂, α * δ₁a, (1 - α) * δ₂b, mul_pos hα0 hδ₁a,
          mul_pos (sub_pos.mpr hα1) hδ₂b, edgeFit_convex hf₁ hf₂ hα0 hα1, ?_, ?_,
          fun w hwa hwb ↦ ?_⟩
        · rw [GeneralizedFlow.netFlow_add, GeneralizedFlow.netFlow_smul,
            GeneralizedFlow.netFlow_smul, h1a, h2rest a hab' hab]; ring
        · rw [GeneralizedFlow.netFlow_add, GeneralizedFlow.netFlow_smul,
            GeneralizedFlow.netFlow_smul, h1rest b hab.symm (Ne.symm hbb'), h2b]; ring
        · rw [GeneralizedFlow.netFlow_add, GeneralizedFlow.netFlow_smul,
            GeneralizedFlow.netFlow_smul]
          by_cases hwb' : w = b'
          · subst hwb'; rw [h1b', h2b']; linarith
          · rw [h1rest w hwa hwb', h2rest w hwb' hwb]; ring
private lemma continuous_netFlow {M V E : Type*} [Fintype E] [DecidableEq V]
    (GN : GeneralizedNetwork M V E) (v : V) :
    Continuous (fun p : (M → ℝ) × (E → ℝ) ↦ GeneralizedFlow.netFlow GN.net p.2 v) := by
  simp only [GeneralizedFlow.netFlow_def]
  refine Continuous.sub (continuous_finsetSum _ fun e _ ↦ ?_)
      (continuous_finsetSum _ fun e _ ↦ ?_) <;> split_ifs
  · exact continuous_const.mul ((continuous_apply e).comp continuous_snd)
  · exact continuous_const
  · exact (continuous_apply e).comp continuous_snd
  · exact continuous_const
private lemma isClosed_isFittingPair {M V E : Type*} [Fintype E] [DecidableEq V]
    (GN : GeneralizedNetwork M V E) (pi : V → ℝ) :
    IsClosed {p : (M → ℝ) × (E → ℝ) | IsFittingPair GN p.1 p.2 pi} := by classical
  have hsup (v : V) : Continuous (fun p : (M → ℝ) × (E → ℝ) ↦ -GN.supplyVec p.1 v) := by
    by_cases hv : v ∈ GN.supplySet <;> [obtain ⟨j, rfl⟩ := hv; skip]
    · simp_rw [GN.supplyVec_apply_supplyVertex]
      exact ((continuous_apply j).comp continuous_fst).neg
    · simp_rw [GN.supplyVec_apply_of_notMem _ hv, neg_zero]; exact continuous_const
  have hc (e : E) : Continuous (fun p : (M → ℝ) × (E → ℝ) ↦ p.2 e) :=
    (continuous_apply e).comp continuous_snd
  have hfeas : IsClosed {p : (M → ℝ) × (E → ℝ) | GN.IsFeasible p.1 p.2} := by
    simp only [GN.isFeasible_iff, Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun e ↦ (isClosed_le continuous_const (hc e)).inter
        (isClosed_le (hc e) continuous_const)).inter
      ((isClosed_iInter fun j ↦ isClosed_le ((continuous_apply j).comp continuous_fst).neg
        (continuous_netFlow GN (GN.supplyVertex j))).inter
      (isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
        isClosed_le continuous_const (continuous_netFlow GN v)))
  simp only [isFittingPair_iff, Set.ofPred_and]
  refine hfeas.inter (IsClosed.inter (by by_cases h : ∀ v, 0 ≤ pi v <;> simp [h])
    (IsClosed.inter (by by_cases h : pi GN.net.sink = 1 <;> simp [h])
    (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))))
  · simp only [Set.ofPred_forall]; refine isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦ ?_
    by_cases h : pi v = 0
    · simp [h]
    · simpa [h, imp_false, not_lt] using isClosed_le (continuous_netFlow GN v) (hsup v)
  · simp only [Set.ofPred_forall]; refine isClosed_iInter fun e ↦ ?_
    by_cases h : GN.net.gain e * pi (GN.net.dst e) - pi (GN.net.src e) ≤ 0
    · simp [h]
    · simpa [h, imp_false, not_lt] using isClosed_le continuous_const (hc e)
  · simp only [Set.ofPred_forall]; refine isClosed_iInter fun e ↦ ?_
    by_cases h : 0 ≤ GN.net.gain e * pi (GN.net.dst e) - pi (GN.net.src e)
    · simp [h]
    · simpa [h, imp_false, not_lt] using isClosed_le (hc e) continuous_const
end PathPerturb

section PullbackAndReroute
variable {M V E : Type*} [Fintype E] [DecidableEq V]

/-- Optimality predicate for `Pullback-Flow(x, f, pi)`. -/
def IsPullbackOptimal (GN : GeneralizedNetwork M V E) (x : M → ℝ) (f : E → ℝ) (pi : V → ℝ)
    (x' : M → ℝ) (f' : E → ℝ) : Prop :=
  x' ∈ nonnegOrthant M ∧ x' ≤ x ∧ IsFittingPair GN x' f' pi ∧
    GeneralizedFlow.netFlow GN.net f' GN.net.sink ≤ GeneralizedFlow.netFlow GN.net f GN.net.sink ∧
    ∀ x'' f'', x'' ∈ nonnegOrthant M → x'' ≤ x → IsFittingPair GN x'' f'' pi →
      GeneralizedFlow.netFlow GN.net f' GN.net.sink ≤
        GeneralizedFlow.netFlow GN.net f'' GN.net.sink

theorem isPullbackOptimal_def (GN : GeneralizedNetwork M V E) (x : M → ℝ) (f : E → ℝ)
    (pi : V → ℝ) (x' : M → ℝ) (f' : E → ℝ) :
    IsPullbackOptimal GN x f pi x' f' =
      (x' ∈ nonnegOrthant M ∧ x' ≤ x ∧ IsFittingPair GN x' f' pi ∧
        GeneralizedFlow.netFlow GN.net f' GN.net.sink ≤
          GeneralizedFlow.netFlow GN.net f GN.net.sink ∧
        ∀ x'' f'', x'' ∈ nonnegOrthant M → x'' ≤ x → IsFittingPair GN x'' f'' pi →
          GeneralizedFlow.netFlow GN.net f' GN.net.sink ≤
            GeneralizedFlow.netFlow GN.net f'' GN.net.sink) := rfl

@[simp, grind =] theorem isPullbackOptimal_iff {GN : GeneralizedNetwork M V E}
    {x : M → ℝ} {f : E → ℝ} {pi : V → ℝ} {x' : M → ℝ} {f' : E → ℝ} :
    IsPullbackOptimal GN x f pi x' f' ↔
      x' ∈ nonnegOrthant M ∧ x' ≤ x ∧ IsFittingPair GN x' f' pi ∧
        GeneralizedFlow.netFlow GN.net f' GN.net.sink ≤
          GeneralizedFlow.netFlow GN.net f GN.net.sink ∧
        ∀ x'' f'', x'' ∈ nonnegOrthant M → x'' ≤ x → IsFittingPair GN x'' f'' pi →
          GeneralizedFlow.netFlow GN.net f' GN.net.sink ≤
            GeneralizedFlow.netFlow GN.net f'' GN.net.sink := Iff.rfl

/-- Existence of a `Pullback-Flow` optimal solution `(x', f')`. -/
theorem exists_isPullbackOptimal (GN : GeneralizedNetwork M V E)
    {x : M → ℝ} {f : E → ℝ} {pi : V → ℝ}
    (hx : x ∈ nonnegOrthant M) (hfit : IsFittingPair GN x f pi) :
    ∃ x' f', IsPullbackOptimal GN x f pi x' f' := by
  let S : Set ((M → ℝ) × (E → ℝ)) :=
    {p | p.1 ∈ nonnegOrthant M ∧ p.1 ≤ x ∧ IsFittingPair GN p.1 p.2 pi}
  have hS_closed : IsClosed S := by
    simp only [S, mem_nonnegOrthant_iff, Pi.le_def, Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun j ↦ isClosed_le continuous_const
        ((continuous_apply j).comp continuous_fst)).inter
      ((isClosed_iInter fun j ↦ isClosed_le ((continuous_apply j).comp continuous_fst)
        continuous_const).inter (isClosed_isFittingPair GN pi))
  have hS_compact : IsCompact S := ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)).of_isClosed_subset hS_closed
    fun ⟨x', f'⟩ ⟨hx', hlex, hfit'⟩ ↦ ⟨fun j _ ↦ ⟨hx' j, hlex j⟩,
      fun e _ ↦ ⟨hfit'.isFeasible.nonneg e, hfit'.isFeasible.le_cap e⟩⟩
  obtain ⟨⟨x', f'⟩, hmem, hmin⟩ := hS_compact.exists_isMinOn
    ⟨(x, f), hx, fun _ ↦ le_rfl, hfit⟩ (continuous_netFlow GN GN.net.sink).continuousOn
  exact ⟨x', f', hmem.1, hmem.2.1, hmem.2.2, @hmin (x, f) ⟨hx, fun _ ↦ le_rfl, hfit⟩,
    fun x'' f'' hx'' hlex'' hfit'' ↦ @hmin (x'', f'') ⟨hx'', hlex'', hfit''⟩⟩
private lemma isFittingPair_of_scaled_perturb {GN : GeneralizedNetwork M V E}
    {x' x'' : M → ℝ} {f' f₁ : E → ℝ} {pi : V → ℝ} {a b : V} {δa δb θ : ℝ}
    (hfit' : IsFittingPair GN x' f' pi) (hf₁ : EdgeFit GN pi f₁) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hfa : GeneralizedFlow.netFlow GN.net f₁ a = GeneralizedFlow.netFlow GN.net f' a - δa)
    (hfb : GeneralizedFlow.netFlow GN.net f₁ b = GeneralizedFlow.netFlow GN.net f' b + δb)
    (hfrest : ∀ w, w ≠ a → w ≠ b →
      GeneralizedFlow.netFlow GN.net f₁ w = GeneralizedFlow.netFlow GN.net f' w)
    (ha_tight : a = GN.net.sink ∨ GeneralizedFlow.netFlow GN.net f' a = -GN.supplyVec x' a)
    (hx'' : ∀ v, v ≠ GN.net.sink → -GN.supplyVec x'' v =
      -GN.supplyVec x' v + (if v = a then -θ * δa else if v = b then θ * δb else 0)) :
    let f'' : E → ℝ := if θ = 1 then f₁ else (1 - θ) • f' + θ • f₁
    IsFittingPair GN x'' f'' pi ∧ ∀ v, GeneralizedFlow.netFlow GN.net f'' v =
      GeneralizedFlow.netFlow GN.net f' v +
        (if v = a then -θ * δa else if v = b then θ * δb else 0) := by classical
  intro f''; have hf'' : EdgeFit GN pi f'' := by
    by_cases h1 : θ = 1 <;> [simp [f'', h1, hf₁];
      simpa [f'', h1, add_comm] using
        edgeFit_convex hf₁ (EdgeFit.of_fitting hfit') hθ0 (lt_of_le_of_ne hθ1 h1)]
  have hnet_v (v) : GeneralizedFlow.netFlow GN.net f'' v = GeneralizedFlow.netFlow GN.net f' v +
      (if v = a then -θ * δa else if v = b then θ * δb else 0) := by
    have heq : GeneralizedFlow.netFlow GN.net f'' v =
        (1 - θ) * GeneralizedFlow.netFlow GN.net f' v + θ * GeneralizedFlow.netFlow GN.net f₁ v :=
      by by_cases h1 : θ = 1 <;> simp [f'', h1, GeneralizedFlow.netFlow_add,
        GeneralizedFlow.netFlow_smul]
    rw [heq]; by_cases hva : v = a
    · subst hva; rw [hfa]; simp; ring
    · by_cases hvb : v = b
      · subst hvb; rw [hfb, ite_eq_right_iff.mpr (fun h ↦ absurd h hva)]; simp; ring
      · rw [hfrest v hva hvb, ite_eq_right_iff.mpr (fun h ↦ absurd h hva),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hvb)]; ring
  refine ⟨⟨(GN.isFeasible_iff x'' f'').mpr ⟨hf''.1, fun i ↦ ?_, fun v hvS hvt ↦ ?_⟩,
      hfit'.nonneg, hfit'.sink_eq_one, fun v hvt hlt ↦ ?_, hf''.2.1, hf''.2.2⟩, hnet_v⟩
  · have hsup := hx'' _ (GN.disjoint_sink i)
    rw [GN.supplyVec_apply_supplyVertex, GN.supplyVec_apply_supplyVertex] at hsup
    rw [hnet_v, hsup]; have h0 := hfit'.isFeasible.supply_le_netFlow i
    by_cases hva : GN.supplyVertex i = a
    · rcases ha_tight with ha_s | ha_t
      · exact absurd (hva.trans ha_s) (GN.disjoint_sink i)
      · rw [← hva, GN.supplyVec_apply_supplyVertex] at ha_t; rw [hva] at *; linarith
    · linarith
  · have hsup := hx'' v hvt
    rw [GN.supplyVec_apply_of_notMem _ hvS, GN.supplyVec_apply_of_notMem _ hvS, neg_zero] at hsup
    rw [hnet_v]; have h0 := hfit'.isFeasible.zero_le_netFlow hvS hvt; by_cases hva : v = a
    · rcases ha_tight with ha_s | ha_t
      · exact absurd (hva.trans ha_s) hvt
      · rw [GN.supplyVec_apply_of_notMem _ (hva ▸ hvS), neg_zero] at ha_t
        rw [hva] at h0 hsup ⊢; simp only [↓reduceIte] at hsup ⊢; linarith
    · linarith
  · rw [hnet_v, hx'' v hvt] at hlt; exact hfit'.eq_zero_of_lt_netFlow hvt (by linarith)

/-- For any `Pullback-Flow` optimal `(x', f')`, `Gaux_{f', pi}` contains no directed path from the
sink to any positive-supply node `j` with `0 < x' j`. -/
theorem not_auxReachable_of_isPullbackOptimal {GN : GeneralizedNetwork M V E}
    {x : M → ℝ} {f : E → ℝ} {pi : V → ℝ} {x' : M → ℝ} {f' : E → ℝ}
    (hopt : IsPullbackOptimal GN x f pi x' f') {j : M} (hj : 0 < x' j) :
    ¬ AuxReachable GN f' pi GN.net.sink (GN.supplyVertex j) := by classical
  intro hreach; rcases hopt with ⟨hx', hlex, hfit', _, hmin⟩
  obtain ⟨f₁, δs, δj, hδs, hδj, hf₁, hfs, hfj, hf_rest⟩ :=
    exists_path_flow_perturb (EdgeFit.of_fitting hfit') (GN.disjoint_sink j).symm hreach
  let θ : ℝ := min 1 (x' j / δj); have hθ0 : 0 < θ := lt_min zero_lt_one (div_pos hj hδj)
  have hθδj : θ * δj ≤ x' j := (le_div_iff₀ hδj).mp (min_le_right _ _)
  let x'' : M → ℝ := x' + Pi.single j (-(θ * δj))
  obtain ⟨hfit'', hnet_v⟩ := isFittingPair_of_scaled_perturb (x'' := x'')
    hfit' hf₁ hθ0 (min_le_left _ _) hfs hfj hf_rest (Or.inl rfl) fun v _ ↦ by
      simp only [x'', GN.supplyVec_add_single]
      split_ifs with h1
      · simp [h1]; ring
      · simp
  have hlt_sink : GeneralizedFlow.netFlow GN.net
      (if θ = 1 then f₁ else (1 - θ) • f' + θ • f₁) GN.net.sink <
      GeneralizedFlow.netFlow GN.net f' GN.net.sink := by
    have hpos := mul_pos hθ0 hδs; rw [hnet_v GN.net.sink]; simp only [↓reduceIte, neg_mul]
    linarith
  exact absurd (hmin x'' _ (fun i ↦ by by_cases hi : i = j <;> simp [x'', hi, hx' i]; linarith)
    (fun i ↦ by
      by_cases hi : i = j <;> simp [x'', hi, hlex i]; linarith [hlex j, mul_pos hθ0 hδj])
    hfit'') (not_le_of_gt hlt_sink)

/-- Optimality predicate for `Reroute-Flow(x, f, pi, k)`. -/
def IsRerouteOptimal (GN : GeneralizedNetwork M V E) (x : M → ℝ) (f : E → ℝ) (pi : V → ℝ)
    (k : M) (x' : M → ℝ) (f' : E → ℝ) : Prop :=
  x' ∈ nonnegOrthant M ∧ x k ≤ x' k ∧ (∀ j, j ≠ k → x' j ≤ x j) ∧ IsFittingPair GN x' f' pi ∧
    GeneralizedFlow.netFlow GN.net f GN.net.sink ≤ GeneralizedFlow.netFlow GN.net f' GN.net.sink ∧
    ∀ x'' f'', x'' ∈ nonnegOrthant M → x k ≤ x'' k → (∀ j, j ≠ k → x'' j ≤ x j) →
      IsFittingPair GN x'' f'' pi → GeneralizedFlow.netFlow GN.net f GN.net.sink ≤
        GeneralizedFlow.netFlow GN.net f'' GN.net.sink → x'' k ≤ x' k

theorem isRerouteOptimal_def (GN : GeneralizedNetwork M V E) (x : M → ℝ) (f : E → ℝ)
    (pi : V → ℝ) (k : M) (x' : M → ℝ) (f' : E → ℝ) :
    IsRerouteOptimal GN x f pi k x' f' =
      (x' ∈ nonnegOrthant M ∧ x k ≤ x' k ∧ (∀ j, j ≠ k → x' j ≤ x j) ∧
        IsFittingPair GN x' f' pi ∧
        GeneralizedFlow.netFlow GN.net f GN.net.sink ≤
          GeneralizedFlow.netFlow GN.net f' GN.net.sink ∧
        ∀ x'' f'', x'' ∈ nonnegOrthant M → x k ≤ x'' k → (∀ j, j ≠ k → x'' j ≤ x j) →
          IsFittingPair GN x'' f'' pi → GeneralizedFlow.netFlow GN.net f GN.net.sink ≤
            GeneralizedFlow.netFlow GN.net f'' GN.net.sink → x'' k ≤ x' k) := rfl

@[simp, grind =] theorem isRerouteOptimal_iff {GN : GeneralizedNetwork M V E}
    {x : M → ℝ} {f : E → ℝ} {pi : V → ℝ} {k : M} {x' : M → ℝ} {f' : E → ℝ} :
    IsRerouteOptimal GN x f pi k x' f' ↔
      x' ∈ nonnegOrthant M ∧ x k ≤ x' k ∧ (∀ j, j ≠ k → x' j ≤ x j) ∧
        IsFittingPair GN x' f' pi ∧
        GeneralizedFlow.netFlow GN.net f GN.net.sink ≤
          GeneralizedFlow.netFlow GN.net f' GN.net.sink ∧
        ∀ x'' f'', x'' ∈ nonnegOrthant M → x k ≤ x'' k → (∀ j, j ≠ k → x'' j ≤ x j) →
          IsFittingPair GN x'' f'' pi → GeneralizedFlow.netFlow GN.net f GN.net.sink ≤
            GeneralizedFlow.netFlow GN.net f'' GN.net.sink → x'' k ≤ x' k := Iff.rfl

/-- Existence of a `Reroute-Flow` optimal solution `(x', f')` when
`0 < pi (GN.supplyVertex k)`. -/
theorem exists_isRerouteOptimal [Finite M] [Finite V] (GN : GeneralizedNetwork M V E)
    {x : M → ℝ} {f : E → ℝ} {pi : V → ℝ} {k : M}
    (hx : x ∈ nonnegOrthant M) (hfit : IsFittingPair GN x f pi)
    (hk : 0 < pi (GN.supplyVertex k)) :
    ∃ x' f', IsRerouteOptimal GN x f pi k x' f' := by
  classical
  cases nonempty_fintype M; cases nonempty_fintype V
  let B : ℝ := (∑ e : E, GN.net.gain e * GN.net.cap e) / pi (GN.supplyVertex k)
  have hbound (x'' f'') (hx'' : x'' ∈ nonnegOrthant M) (hfit'' : IsFittingPair GN x'' f'' pi) :
      x'' k ≤ B := by
    have hle0 := hfit''.netFlow_sink_le (GN.isFeasible_zero (zero_mem_nonnegOrthant M))
    rw [GeneralizedFlow.netFlow_zero] at hle0
    simp only [Pi.zero_apply, zero_sub, mul_neg, Finset.sum_neg_distrib] at hle0
    have hsingle := Finset.single_le_sum
      (fun j _ ↦ mul_nonneg (hfit''.nonneg (GN.supplyVertex j)) (hx'' j)) (Finset.mem_univ k)
    exact (le_div_iff₀' hk).mpr
      (by linarith [hfit''.isFeasible.to_isFeasibleFlow.netFlow_sink_le_sum_gain_mul_cap])
  let S : Set ((M → ℝ) × (E → ℝ)) :=
    {p | p.1 ∈ nonnegOrthant M ∧ x k ≤ p.1 k ∧ (∀ j, j ≠ k → p.1 j ≤ x j) ∧
      IsFittingPair GN p.1 p.2 pi ∧ GeneralizedFlow.netFlow GN.net f GN.net.sink ≤
        GeneralizedFlow.netFlow GN.net p.2 GN.net.sink}
  have hS_closed : IsClosed S := by
    simp only [S, mem_nonnegOrthant_iff, Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun j ↦ isClosed_le continuous_const
        ((continuous_apply j).comp continuous_fst)).inter
      ((isClosed_le continuous_const ((continuous_apply k).comp continuous_fst)).inter
      ((isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
        isClosed_le ((continuous_apply j).comp continuous_fst) continuous_const).inter
      ((isClosed_isFittingPair GN pi).inter
        (isClosed_le continuous_const (continuous_netFlow GN GN.net.sink)))))
  let K : Set ((M → ℝ) × (E → ℝ)) :=
    (Set.univ.pi fun j ↦ Set.Icc 0 (if j = k then B else x j)) ×ˢ
      (Set.univ.pi fun e ↦ Set.Icc 0 (GN.net.cap e))
  have hS_compact : IsCompact S := ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      (isCompact_univ_pi fun _ ↦ isCompact_Icc) : IsCompact K).of_isClosed_subset hS_closed
    fun ⟨x', f'⟩ ⟨hx', _, hle, hfit', _⟩ ↦ ⟨fun j _ ↦ ⟨hx' j, by
      by_cases hj : j = k <;> simp [hj, hbound x' f' hx' hfit', hle j]⟩,
      fun e _ ↦ ⟨hfit'.isFeasible.nonneg e, hfit'.isFeasible.le_cap e⟩⟩
  obtain ⟨⟨x', f'⟩, hmem, hmax⟩ := hS_compact.exists_isMaxOn
    ⟨(x, f), hx, le_rfl, fun _ _ ↦ le_rfl, hfit, le_rfl⟩
    ((continuous_apply k).comp continuous_fst).continuousOn
  exact ⟨x', f', hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2.1, hmem.2.2.2.2,
    fun x'' f'' hx'' hxk'' hlex'' hfit'' hsink'' ↦ @hmax (x'', f'')
      ⟨hx'', hxk'', hlex'', hfit'', hsink''⟩⟩

/-- For any `Reroute-Flow` optimal `(x', f')` with `0 < pi (GN.supplyVertex k)`, `Gaux_{f', pi}`
contains no directed path from `k` to `sink` or any `j ≠ k` with `0 < x' j`. -/
theorem not_auxReachable_of_isRerouteOptimal {GN : GeneralizedNetwork M V E}
    {x : M → ℝ} {f : E → ℝ} {pi : V → ℝ} {k : M} {x' : M → ℝ} {f' : E → ℝ}
    (hopt : IsRerouteOptimal GN x f pi k x' f') (hk : 0 < pi (GN.supplyVertex k))
    {w : V} (hw : w = GN.net.sink ∨ ∃ j : M, j ≠ k ∧ 0 < x' j ∧ w = GN.supplyVertex j) :
    ¬ AuxReachable GN f' pi (GN.supplyVertex k) w := by
  classical
  intro hreach; rcases hopt with ⟨hx', hxk, hlex, hfit', hsink, hmax⟩
  have hne_kw : GN.supplyVertex k ≠ w := by
    rcases hw with rfl | ⟨j, hjk, _, rfl⟩
    · exact GN.disjoint_sink k
    · exact fun h ↦ hjk (GN.supplyVertex.injective h).symm
  obtain ⟨f₁, δk, δw, hδk, hδw, hf₁, hfk, hfw, hf_rest⟩ :=
    exists_path_flow_perturb (EdgeFit.of_fitting hfit') hne_kw hreach
  have hk_tight : GeneralizedFlow.netFlow GN.net f' (GN.supplyVertex k) =
      -GN.supplyVec x' (GN.supplyVertex k) := le_antisymm
    (not_lt.mp fun hlt ↦ hk.ne' (hfit'.eq_zero_of_lt_netFlow (GN.disjoint_sink k) hlt))
    (by simpa using hfit'.isFeasible.supply_le_netFlow k)
  rcases hw with rfl | ⟨j, hjk, hj_pos, rfl⟩
  · let x'' : M → ℝ := x' + Pi.single k δk
    obtain ⟨hfit'', hnet_v⟩ := isFittingPair_of_scaled_perturb (x'' := x'')
      hfit' hf₁ one_pos le_rfl hfk hfw hf_rest (Or.inr hk_tight) fun v _ ↦ by
        simp only [x'', GN.supplyVec_add_single]
        split_ifs with h1
        · simp [h1]; ring
        · simp
    have hsink'' : GeneralizedFlow.netFlow GN.net f GN.net.sink ≤ GeneralizedFlow.netFlow GN.net
        (if (1 : ℝ) = 1 then f₁ else ((1 : ℝ) - 1) • f' + (1 : ℝ) • f₁) GN.net.sink := by
      rw [hnet_v GN.net.sink]; simp [(GN.disjoint_sink k).symm]; linarith
    have hle := hmax x'' _ (fun i ↦ by
        by_cases hi : i = k
        · simp [x'', hi]; linarith [hx' k]
        · simp [x'', hi, hx' i])
      (by simp [x'']; linarith) (fun i hik ↦ by simp [x'', hik, hlex i hik]) hfit'' hsink''
    simp only [x'', Pi.add_apply, Pi.single_eq_same] at hle; linarith
  · let θ : ℝ := min 1 (x' j / δw); have hθ0 : 0 < θ := lt_min zero_lt_one (div_pos hj_pos hδw)
    have hθδw : θ * δw ≤ x' j := (le_div_iff₀ hδw).mp (min_le_right _ _)
    let x'' : M → ℝ := x' + Pi.single k (θ * δk) + Pi.single j (-(θ * δw))
    obtain ⟨hfit'', hnet_v⟩ := isFittingPair_of_scaled_perturb (x'' := x'')
      hfit' hf₁ hθ0 (min_le_left _ _) hfk hfw hf_rest (Or.inr hk_tight) fun v _ ↦ by
        simp only [x'', GN.supplyVec_add_single]
        by_cases h1 : v = GN.supplyVertex k
        · subst h1; simp [hne_kw]; ring
        · by_cases h2 : v = GN.supplyVertex j
          · subst h2; simp [h1]; ring
          · simp [h1, h2]
    have hsink'' : GeneralizedFlow.netFlow GN.net f GN.net.sink ≤ GeneralizedFlow.netFlow GN.net
        (if θ = 1 then f₁ else (1 - θ) • f' + θ • f₁) GN.net.sink := by
      rw [hnet_v GN.net.sink]; simp [(GN.disjoint_sink k).symm, (GN.disjoint_sink j).symm]
      linarith
    have hle := hmax x'' _ (fun i ↦ by
        by_cases hik : i = k
        · subst hik; simp [x'', hjk.symm]; linarith [hx' i, mul_pos hθ0 hδk]
        · by_cases hij : i = j
          · subst hij; simp [x'', hik]; linarith
          · simp [x'', hik, hij, hx' i]) (by simp [x'', hjk.symm]; linarith [mul_pos hθ0 hδk])
      (fun i hik ↦ by
        by_cases hij : i = j
        · subst hij; simp [x'', hik]; linarith [hlex i hik, mul_pos hθ0 hδw]
        · simp [x'', hik, hij, hlex i hik]) hfit'' hsink''
    simp only [x'', Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hjk.symm] at hle
    linarith [mul_pos hθ0 hδk]
end PullbackAndReroute
end AuxNetworkAndSubroutines

end Papers.arxiv_2402_09994
