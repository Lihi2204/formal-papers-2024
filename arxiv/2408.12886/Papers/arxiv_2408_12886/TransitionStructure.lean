module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kenichi Bannai and Makiko Sasada, "On Uniform Functions on Configuration Spaces of Large Scale
Interacting Systems", arXiv:2408.12886, https://arxiv.org/abs/2408.12886,
DOI: 10.30757/ALEA.v23-25. Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.GroupTheory.Perm.Fin
public import Papers.arxiv_2408_12886.UniformDifference

/-!
# Configuration Space with Transition Structure and Main Classification Theorem

Formalizes transition invariance on $(S^X, \Phi_E)$ (`def: CSTS`), invariance of $\xi_X$
(`lem: CQ`), reachability under site permutations (`lem: bijection`), single-site uniformity and
vanishing of higher-support components (`lem: vertex`, `lem: single`), and the main theorem
(`thm: main` / `thm: 1`) characterizing transition-invariant uniform functions on infinite graphs
as sums of local conserved quantities, following Section 3 of Bannai and Sasada, *On Uniform
Functions on Configuration Spaces of Large Scale Interacting Systems*.

## Main declarations

- `Papers.arxiv_2408_12886.IsTransitionInvariantFun`,
  `Papers.arxiv_2408_12886.IsTransitionInvariant`,
  `Papers.arxiv_2408_12886.conservedModConstToUniform_isTransitionInvariant`: invariance via
  transitions and Lemma `lem: CQ`.
- `Papers.arxiv_2408_12886.reachable_permute_of_isExchangeable`,
  `Papers.arxiv_2408_12886.exactSupportComponent_singleton_independent`,
  `Papers.arxiv_2408_12886.exactSupportComponent_eq_zero_of_two_le_card`: Lemmas
  `lem: bijection`, `lem: vertex`, and `lem: single`.
- `Papers.arxiv_2408_12886.exists_conservedQuantity_of_isTransitionInvariant`: Main Theorem
  `thm: main` (`thm: 1`).

## Source correspondence

All references are to `_UniformFunctions_v1.6.tex`
(`arXiv:2408.12886`, Sections 1 and 3):
- `\label{lem: difference}`: `uniformDiff_eq_zero_of_reachable`.
- `\label{lem: CQ}`: `conservedModConstToUniform_isTransitionInvariant`.
- `\label{lem: bijection}`: `reachable_siteSwap_of_isExchangeable`,
  `reachable_permute_of_isExchangeable`.
- `\label{lem: vertex}`: `exactSupportComponent_singleton_independent`.
- `\label{lem: single}`: `exists_finset_card_eq_and_diam_gt`,
  `exactSupportComponent_eq_zero_of_two_le_card`.
- `\label{thm: main}` (and `\label{thm: 1}`): `exists_conservedQuantity_of_isTransitionInvariant`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_12886

open Finset Function Set Relation

section TransitionInvariance

variable {S X : Type*}

/-- Transition invariance for a function $f : S^X_* \to \mathbb{R}$: $f(\eta') - f(\eta) = 0$
for every transition $(\eta, \eta') \in \Phi_E$ with $\eta, \eta' \in S^X_*$ (`def: CSTS`,
Section 3). -/
def IsTransitionInvariantFun (D : Digraph X) (ϕ : Digraph (S × S)) {s₀ : S}
    (f : FiniteSupportConfig S X s₀ → ℝ) : Prop :=
  ∀ η η' : FiniteSupportConfig S X s₀,
    (transitionDigraph D ϕ).Adj η.1 η'.1 → f η' - f η = 0

/-- Transition invariance for a uniform function $F \in C^0_{\mathrm{unif}}(S^X_{s_0})$:
$F(\eta') - F(\eta) = 0$ for every transition $(\eta, \eta') \in \Phi_E$ (Section 3). -/
def IsTransitionInvariant {D : Digraph X} (hD : IsConnectedLocallyFinite D)
    (ϕ : Digraph (S × S)) {s₀ : S} (F : UniformFunctionsModConst S X D s₀) : Prop :=
  ∀ η η' : Config S X, (h : (transitionDigraph D ϕ).Adj η η') →
    uniformDiff hD s₀ η η' (configDiffSet_finite_of_adj h) F = 0

/-- For a uniform function $f \in C_{\mathrm{unif}}(S^X_{s_0})$, transition invariance in
$C^0_{\mathrm{unif}}(S^X_{s_0})$ is equivalent to `IsTransitionInvariantFun D ϕ f`. -/
theorem isTransitionInvariant_mk_iff {D : Digraph X} (hD : IsConnectedLocallyFinite D)
    (ϕ : Digraph (S × S)) {s₀ : S} (f : uniformFunctions S X D s₀) :
    IsTransitionInvariant hD ϕ (Submodule.Quotient.mk f) ↔
      IsTransitionInvariantFun D ϕ f.1 := by
  classical
  constructor
  · intro hinv η η' hadj
    have hdiff := hinv η.1 η'.1 hadj
    rw [uniformDiff_mk, uniformDiffFun_eq_sub_of_finiteSupport hD s₀ f.2 η η'] at hdiff
    exact hdiff
  · intro hfun η η' hadj
    rcases hadj with ⟨x, y, hadjD, hadjϕ, hrest⟩
    obtain ⟨k, hk, hfk⟩ := (isUniform_iff_nat D f.1).mp f.2
    let hfin := configDiffSet_finite_of_adj ⟨x, y, hadjD, hadjϕ, hrest⟩
    let I := intersectingBoundedFinsets hD k hfin.toFinset
    let B : Finset X := {x, y} ∪ I.biUnion id
    have hB : ∀ Λ ∈ I, Λ ⊆ B := fun Λ hΛ ↦
      (Finset.subset_biUnion_of_mem id hΛ).trans Finset.subset_union_right
    rw [uniformDiff_mk, uniformDiffFun_eq_withCutoff hD s₀ hk hfk,
      uniformDiffWithCutoff_eq_sub_restrict hD s₀ hk hfk η η' hfin B hB]
    let ηB := restrictFinsetToFinite s₀ B η
    let η'B := restrictFinsetToFinite s₀ B η'
    have hxB : x ∈ (B : Set X) := by simp [B]
    have hyB : y ∈ (B : Set X) := by simp [B]
    have hadjB : (transitionDigraph D ϕ).Adj ηB.1 η'B.1 := by
      refine ⟨x, y, hadjD, ?_, fun z hzx hzy ↦ ?_⟩
      · simpa [ηB, η'B, hxB, hyB] using hadjϕ
      · by_cases hzB : z ∈ (B : Set X)
        · simp [ηB, η'B, hzB, hrest z hzx hzy]
        · simp [ηB, η'B, hzB]
    exact hfun ηB η'B hadjB

/-- Along any path in $(S^X, \Phi_E)$, a transition-invariant uniform function has zero
difference (`lem: difference`). -/
theorem uniformDiff_eq_zero_of_reachable {D : Digraph X} (hD : IsConnectedLocallyFinite D)
    {ϕ : Digraph (S × S)} {s₀ : S} {F : UniformFunctionsModConst S X D s₀}
    (hinv : IsTransitionInvariant hD ϕ F) {η η' : Config S X}
    (hreach : ReflTransGen (transitionDigraph D ϕ).Adj η η') :
    uniformDiff hD s₀ η η' (configDiffSet_finite_of_reachable hreach) F = 0 := by
  induction hreach with
  | refl =>
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ F
    obtain ⟨k, hk, hfk⟩ := (isUniform_iff_nat D f.1).mp f.2
    rw [uniformDiff_mk, uniformDiffFun_eq_withCutoff hD s₀ hk hfk, uniformDiffWithCutoff_def]
    simp
  | @tail b c hab hbc ih =>
    rw [uniformDiff_trans hD s₀ F _ _ _ (configDiffSet_finite_of_reachable hab)
      (configDiffSet_finite_of_adj hbc), ih, hinv b c hbc, add_zero]

/-- On $S^X_*$, a transition-invariant function is constant on connected components of
$(S^X_*, \Phi_E^*)$. -/
theorem eq_of_isTransitionInvariantFun_of_reachable {D : Digraph X} {ϕ : Digraph (S × S)}
    {s₀ : S} {f : FiniteSupportConfig S X s₀ → ℝ} (hinv : IsTransitionInvariantFun D ϕ f)
    {η η' : FiniteSupportConfig S X s₀}
    (hreach : ReflTransGen (transitionDigraph D ϕ).Adj η.1 η'.1) :
    f η' = f η := by
  suffices h : ∀ c : Config S X, ReflTransGen (transitionDigraph D ϕ).Adj η.1 c →
      ∀ hc : (configSupport s₀ c).Finite, f ⟨c, hc⟩ = f η from h η'.1 hreach η'.2
  intro c hreach_c
  induction hreach_c with
  | refl => intro _; rfl
  | @tail b d hab hbd ih =>
    intro hd
    have hb : (configSupport s₀ b).Finite := finiteSupport_of_reachable η.2 hab
    have hstep := hinv ⟨b, hb⟩ ⟨d, hd⟩ hbd
    linarith [ih hb]

/-- Lemma `lem: CQ`: For any conserved quantity $\xi \in \mathrm{Consv}^\phi(S)$, the uniform
function $\xi_X$ is invariant via transitions of $(S^X, \Phi_E)$. -/
theorem conservedModConstToUniform_isTransitionInvariant {D : Digraph X}
    (hD : IsConnectedLocallyFinite D) (ϕ : Digraph (S × S)) (s₀ : S)
    (Ξ : ConservedQuantitiesModConst S ϕ) :
    IsTransitionInvariant hD ϕ (conservedModConstToUniform D hD ϕ s₀ Ξ) := by
  classical
  obtain ⟨ξ, rfl, h0⟩ := exists_normalized_rep_conservedQuantitiesModConst s₀ Ξ
  rw [conservedModConstToUniform_mk, conservedUniformSum_def, uniformlyLocalSumModConst_def,
    isTransitionInvariant_mk_iff]
  intro η η' hadj
  rcases hadj with ⟨x, y, _, hadjϕ, hrest⟩
  change uniformlyLocalSum s₀ (siteObservable ξ.1) η' -
      uniformlyLocalSum s₀ (siteObservable ξ.1) η = 0
  rw [uniformlyLocalSum_siteObservable_apply, uniformlyLocalSum_siteObservable_apply]
  let A : Finset X := η.supp ∪ η'.supp ∪ {x, y}
  have hsum_eta : ∑ z ∈ η.supp, (ξ.1 (η.1 z) - ξ.1 s₀) =
      ∑ z ∈ A, (ξ.1 (η.1 z) - ξ.1 s₀) := by
    refine Finset.sum_subset (Finset.subset_union_left.trans' Finset.subset_union_left) ?_
    intro z _ hznot
    rw [FiniteSupportConfig.mem_supp_iff, not_not] at hznot
    simp [hznot]
  have hsum_eta' : ∑ z ∈ η'.supp, (ξ.1 (η'.1 z) - ξ.1 s₀) =
      ∑ z ∈ A, (ξ.1 (η'.1 z) - ξ.1 s₀) := by
    refine Finset.sum_subset (Finset.subset_union_left.trans' Finset.subset_union_right) ?_
    intro z _ hznot
    rw [FiniteSupportConfig.mem_supp_iff, not_not] at hznot
    simp [hznot]
  rw [hsum_eta', hsum_eta, ← Finset.sum_sub_distrib]
  have hcons := (isConservedQuantity_iff_adj ϕ ξ.1).mp ξ.2 (η.1 x) (η.1 y) (η'.1 x) (η'.1 y) hadjϕ
  by_cases hxy : x = y
  · subst hxy
    have h1 : ξ.1 (η'.1 x) = ξ.1 (η.1 x) := by linarith
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases hzx : z = x
    · subst hzx
      simp [h1]
    · simp [hrest z hzx hzx]
  · have hxA : x ∈ A := by simp [A]
    have hyA : y ∈ A := by simp [A]
    rw [← Finset.add_sum_erase A _ hxA]
    have hyA' : y ∈ A.erase x := Finset.mem_erase.mpr ⟨Ne.symm hxy, hyA⟩
    rw [← Finset.add_sum_erase (A.erase x) _ hyA']
    have hrest_zero :
        ∑ z ∈ (A.erase x).erase y, ((ξ.1 (η'.1 z) - ξ.1 s₀) - (ξ.1 (η.1 z) - ξ.1 s₀)) = 0 := by
      refine Finset.sum_eq_zero fun z hz ↦ ?_
      have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
      have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
      simp [hrest z hzx hzy]
    rw [hrest_zero]
    linarith

end TransitionInvariance

section ExchangeableReachability

variable {S X : Type*}

/-- Along a single edge $(x, y) \in E$, an exchangeable interaction allows swapping $\eta_x$ and
$\eta_y$ via a finite sequence of transitions in $(S^X, \Phi_E)$. -/
theorem reachable_siteSwap_of_adj [DecidableEq X] {D : Digraph X} {ϕ : Digraph (S × S)}
    (hex : IsExchangeable ϕ) {x y : X} (hadj : D.Adj x y) (η : Config S X) :
    ReflTransGen (transitionDigraph D ϕ).Adj η (η ∘ Equiv.swap x y) := by
  by_cases hxy : x = y
  · subst hxy
    simp only [Equiv.swap_self, Equiv.coe_refl, comp_id]
    exact .refl
  · have hreach := hex (η x) (η y)
    let cfg : S × S → Config S X := fun p ↦ Function.update (Function.update η x p.1) y p.2
    have hcfg_start : cfg (η x, η y) = η := by
      ext z
      by_cases hzy : z = y
      · subst hzy
        simp [cfg]
      · by_cases hzx : z = x
        · subst hzx
          simp [cfg, hzy]
        · simp [cfg, hzy, hzx]
    have hcfg_end : cfg (η y, η x) = η ∘ Equiv.swap x y := by
      ext z
      simp only [cfg, comp_apply]
      by_cases hzx : z = x
      · subst hzx
        simp [hxy]
      · by_cases hzy : z = y
        · subst hzy
          simp
        · simp [Equiv.swap_apply_of_ne_of_ne hzx hzy, hzy, hzx]
    suffices h : ∀ p q : S × S, ReflTransGen ϕ.Adj p q →
        ReflTransGen (transitionDigraph D ϕ).Adj (cfg p) (cfg q) by
      rw [← hcfg_end]
      nth_rw 1 [← hcfg_start]
      exact h _ _ hreach
    intro p q hpq
    induction hpq with
    | refl => exact .refl
    | @tail b c _ hbc ih =>
      refine ih.tail ⟨x, y, hadj, ?_, ?_⟩
      · simp only [cfg, Function.update_self, Function.update_of_ne hxy]
        exact hbc
      · intro z hzx hzy
        simp [cfg, hzx, hzy]

/-- For any two vertices $x, y \in X$ in a connected digraph $(X, E)$ with an exchangeable
interaction $(S, \phi)$, swapping $\eta_x$ and $\eta_y$ preserves the connected component in
$(S^X, \Phi_E)$. -/
theorem reachable_siteSwap_of_isExchangeable [DecidableEq X] {D : Digraph X}
    (hconn : D.IsStronglyConnected) {ϕ : Digraph (S × S)} (hex : IsExchangeable ϕ)
    (x y : X) (η : Config S X) :
    ReflTransGen (transitionDigraph D ϕ).Adj η (η ∘ Equiv.swap x y) := by
  induction (hconn x y) generalizing η with
  | refl =>
    simp only [Equiv.swap_self, Equiv.coe_refl, comp_id]
    exact .refl
  | @tail u v _ hadj ih =>
    by_cases hxu : x = u
    · subst hxu
      exact reachable_siteSwap_of_adj hex hadj η
    · by_cases huv : u = v
      · subst huv
        exact ih η
      · by_cases hxv : x = v
        · subst hxv
          simp only [Equiv.swap_self, Equiv.coe_refl, comp_id]
          exact .refl
        · have hswap : Equiv.swap x v = Equiv.swap x u * Equiv.swap u v * Equiv.swap x u := by
            ext z
            simp only [Equiv.Perm.coe_mul, comp_apply, Equiv.swap_apply_def]
            grind
          have hcomp : η ∘ Equiv.swap x v =
              ((η ∘ Equiv.swap x u) ∘ Equiv.swap u v) ∘ Equiv.swap x u := by
            ext z
            rw [comp_apply, hswap]
            rfl
          rw [hcomp]
          exact (ih η).trans ((reachable_siteSwap_of_adj hex hadj (η ∘ Equiv.swap x u)).trans
            (ih ((η ∘ Equiv.swap x u) ∘ Equiv.swap u v)))

/-- Lemma `lem: bijection`: For a finite subset $\Lambda \subset X$ and any permutation
$\sigma : \Lambda \simeq \Lambda$, the configuration $\eta^\sigma$ given by
$\eta^\sigma_x = \eta_{\sigma(x)}$ for $x \in \Lambda$ and $\eta^\sigma_x = \eta_x$ for
$x \notin \Lambda$ lies in the same connected component of $(S^X, \Phi_E)$ as $\eta$. -/
theorem reachable_permute_of_isExchangeable [DecidableEq X] {D : Digraph X}
    (hconn : D.IsStronglyConnected) {ϕ : Digraph (S × S)} (hex : IsExchangeable ϕ)
    (Λ : Finset X) (σ : Equiv.Perm Λ) (η : Config S X) :
    ReflTransGen (transitionDigraph D ϕ).Adj η (η ∘ Equiv.Perm.extendDomain σ (Equiv.refl _)) := by
  induction σ using Equiv.Perm.swap_induction_on generalizing η with
  | one =>
    simp only [Equiv.Perm.extendDomain_one]
    exact .refl
  | swap_mul f a b hab ih =>
    have hext : Equiv.Perm.extendDomain (Equiv.swap a b * f) (Equiv.refl _) =
        Equiv.swap (a : X) (b : X) * Equiv.Perm.extendDomain f (Equiv.refl _) := by
      ext z
      by_cases hz : z ∈ Λ
      · simp only [Equiv.Perm.extendDomain_apply_subtype _ _ hz, Equiv.refl_symm,
          Equiv.refl_apply, Equiv.Perm.mul_apply]
        set u : Λ := f ⟨z, hz⟩
        by_cases hua : u = a
        · subst hua
          simp
        · by_cases hub : u = b
          · subst hub
            simp [Equiv.swap_apply_right]
          · have hua' : (u : X) ≠ (a : X) := fun h ↦ hua (Subtype.ext h)
            have hub' : (u : X) ≠ (b : X) := fun h ↦ hub (Subtype.ext h)
            simp [Equiv.swap_apply_of_ne_of_ne hua hub,
              Equiv.swap_apply_of_ne_of_ne hua' hub']
      · simp [Equiv.Perm.extendDomain_apply_not_subtype _ _ hz, Equiv.swap_apply_def,
          show z ≠ (a : X) from fun h ↦ hz (h ▸ a.2),
          show z ≠ (b : X) from fun h ↦ hz (h ▸ b.2)]
    have hcomp : η ∘ Equiv.Perm.extendDomain (Equiv.swap a b * f) (Equiv.refl _) =
        (η ∘ Equiv.swap (a : X) (b : X)) ∘ Equiv.Perm.extendDomain f (Equiv.refl _) := by
      ext z
      rw [comp_apply, hext]
      rfl
    rw [hcomp]
    exact (reachable_siteSwap_of_isExchangeable hconn hex a b η).trans
      (ih (η ∘ Equiv.swap (a : X) (b : X)))

end ExchangeableReachability

section MainTheoremProof

variable {S X : Type*}

/-- Single-site excitation configuration equal to $s$ at $x$ and $s_0$ at all $z \neq x$. -/
noncomputable def singleSiteConfig (s₀ : S) (x : X) (s : S) : FiniteSupportConfig S X s₀ := by
  classical
  exact ⟨Function.update (baseConfig s₀) x s, by
    refine (Set.finite_singleton x).subset fun z hz ↦ ?_
    simp only [mem_configSupport_iff, Function.update_apply, baseConfig_apply] at hz
    by_contra hzx
    exact hz (ite_eq_right hzx)⟩

@[simp]
theorem singleSiteConfig_apply_self (s₀ : S) (x : X) (s : S) :
    (singleSiteConfig s₀ x s).1 x = s := by
  classical
  simp [singleSiteConfig]

@[simp]
theorem singleSiteConfig_apply_of_ne (s₀ : S) {x z : X} (hzx : z ≠ x) (s : S) :
    (singleSiteConfig s₀ x s).1 z = s₀ := by
  classical
  simp [singleSiteConfig, hzx]

theorem singleSiteConfig_supp_subset (s₀ : S) (x : X) (s : S) :
    (singleSiteConfig s₀ x s).supp ⊆ {x} := by
  intro z hz
  rw [FiniteSupportConfig.mem_supp_iff] at hz
  rw [Finset.mem_singleton]
  by_contra hzx
  exact hz (singleSiteConfig_apply_of_ne s₀ hzx s)

/-- On a normalized function $f \in C(S^X_*)$ with $f(\star) = 0$, the singleton component
$f^*_{\{x\}}(\eta^x_s)$ equals $f(\eta^x_s)$. -/
theorem exactSupportComponent_singleton_apply (s₀ : S) {f : FiniteSupportConfig S X s₀ → ℝ}
    (hnorm : f (baseFiniteConfig s₀) = 0) (x : X) (s : S) :
    exactSupportComponent s₀ f {x} (singleSiteConfig s₀ x s) = f (singleSiteConfig s₀ x s) := by
  classical
  have hsum := congrFun (exactSupportSum_component s₀ f) (singleSiteConfig s₀ x s)
  rw [exactSupportSum_eq_sum_powerset (exactSupportComponent_isExactSupport s₀ f)
    (singleSiteConfig s₀ x s) (singleSiteConfig_supp_subset s₀ x s)] at hsum
  have hpow : ({x} : Finset X).powerset = {∅, {x}} := by
    ext A
    simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton,
      Finset.subset_singleton_iff]
  rw [hpow, Finset.sum_pair (by simp), exactSupportComponent_empty, hnorm, zero_add] at hsum
  exact hsum

/-- Lemma `lem: vertex`: If $(S, \phi)$ is exchangeable, $(X, E)$ is connected, and
$f \in C(S^X_*)$ is invariant via transitions, then the single-site components
$f^*_{\{x\}}(s) = f^*_{\{x\}}(\eta^x_s)$ are independent of $x \in X$. -/
theorem exactSupportComponent_singleton_independent {D : Digraph X} (hconn : D.IsStronglyConnected)
    {ϕ : Digraph (S × S)} (hex : IsExchangeable ϕ) (s₀ : S)
    {f : FiniteSupportConfig S X s₀ → ℝ} (hinv : IsTransitionInvariantFun D ϕ f)
    (x y : X) (s : S) :
    exactSupportComponent s₀ f {x} (singleSiteConfig s₀ x s) =
      exactSupportComponent s₀ f {y} (singleSiteConfig s₀ y s) := by
  classical
  let g : FiniteSupportConfig S X s₀ → ℝ := fun η ↦ f η - f (baseFiniteConfig s₀)
  have hg_norm : g (baseFiniteConfig s₀) = 0 := sub_self _
  have hg_inv : IsTransitionInvariantFun D ϕ g := by
    intro η η' hadj
    simp only [g]
    linarith [hinv η η' hadj]
  have hcomp_eq : ∀ z : X,
      exactSupportComponent s₀ f {z} (singleSiteConfig s₀ z s) =
        exactSupportComponent s₀ g {z} (singleSiteConfig s₀ z s) := by
    intro z
    have hdiff : f = g + fun _ ↦ f (baseFiniteConfig s₀) := by
      ext η
      simp [g]
    have hc : IsExactSupport s₀ ∅ (fun _ : FiniteSupportConfig S X s₀ ↦ f (baseFiniteConfig s₀)) :=
      isExactSupport_empty_iff.mpr ⟨_, rfl⟩
    rw [hdiff, exactSupportComponent_add,
      exactSupportComponent_of_isExactSupport_ne hc (Finset.singleton_ne_empty z), add_zero]
  rw [hcomp_eq x, hcomp_eq y, exactSupportComponent_singleton_apply s₀ hg_norm x s,
    exactSupportComponent_singleton_apply s₀ hg_norm y s]
  have hswap_cfg : (singleSiteConfig s₀ y s).1 = (singleSiteConfig s₀ x s).1 ∘ Equiv.swap x y := by
    ext z
    simp only [comp_apply]
    by_cases hxy : x = y
    · subst hxy
      simp
    · by_cases hzx : z = x
      · rw [hzx]
        simp [hxy, Ne.symm hxy]
      · by_cases hzy : z = y
        · rw [hzy]
          simp
        · simp [Equiv.swap_apply_of_ne_of_ne hzx hzy, hzy, hzx]
  have hreach := reachable_siteSwap_of_isExchangeable hconn hex x y (singleSiteConfig s₀ x s).1
  rw [← hswap_cfg] at hreach
  exact (eq_of_isTransitionInvariantFun_of_reachable hg_inv hreach).symm

/-- Geometric lemma for Lemma `lem: single`: in a connected locally finite infinite digraph
$(X, E)$, for every $n \ge 2$ and $k \in \mathbb{N}$ there exists a subset $\Lambda' \subset X$
with $|\Lambda'| = n$ and $\mathrm{diam}(\Lambda') > k$. -/
theorem exists_finset_card_eq_and_diam_gt {D : Digraph X} (hD : IsConnectedLocallyFinite D)
    [Infinite X] {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    ∃ Λ' : Finset X, Λ'.card = n ∧ k < setDiam D Λ' := by
  classical
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  have hball_fin : (closedNatBall D x₀ k).Finite := closedNatBall_finite hD.isLocallyFinite x₀ k
  have hcompl_inf : (Set.univ \ closedNatBall D x₀ k).Infinite :=
    Set.infinite_univ.sdiff hball_fin
  obtain ⟨y, hy⟩ := hcompl_inf.nonempty
  have hy_not_ball : y ∉ closedNatBall D x₀ k := hy.2
  have hdist_gt : k < D.dist x₀ y := by
    by_contra hle
    push Not at hle
    apply hy_not_ball
    change D.edist x₀ y ≤ (k : ℕ∞)
    rw [← hD.isStronglyConnected.natCast_dist_eq_edist]
    exact Nat.cast_le.mpr hle
  have hyx₀ : y ≠ x₀ := by
    rintro rfl
    simp at hdist_gt
  have hrest_inf : (Set.univ \ ({x₀, y} : Set X)).Infinite :=
    Set.infinite_univ.sdiff ({x₀, y} : Set X).toFinite
  obtain ⟨T, hT_sub, hT_card⟩ := hrest_inf.exists_subset_card_eq (n - 2)
  have hx₀T : x₀ ∉ T := fun h ↦ by
    have := hT_sub h
    simp at this
  have hyT : y ∉ T := fun h ↦ by
    have := hT_sub h
    simp at this
  refine ⟨insert x₀ (insert y T), ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hyT, hT_card]
    · omega
    · simp [hyx₀.symm, hx₀T]
  · have hle : D.dist x₀ y ≤ setDiam D (insert x₀ (insert y T)) :=
      (setDiam_le_iff hD.isStronglyConnected).mp le_rfl x₀ (by simp) y (by simp)
    omega

/-- Lemma `lem: single`: If $(S, \phi)$ is exchangeable, $(X, E)$ is connected, locally finite,
and infinite, and $f \in C_{\mathrm{unif}}(S^X_{s_0})$ is normalized ($f(\star) = 0$) and
invariant via transitions, then $f^*_\Lambda = 0$ for every finite $\Lambda \subset X$ with
$|\Lambda| \ge 2$. -/
theorem exactSupportComponent_eq_zero_of_two_le_card {D : Digraph X}
    (hD : IsConnectedLocallyFinite D) [Infinite X] {ϕ : Digraph (S × S)} (hex : IsExchangeable ϕ)
    (s₀ : S) {f : FiniteSupportConfig S X s₀ → ℝ} (hf : IsUniform D f)
    (hnorm : f (baseFiniteConfig s₀) = 0) (hinv : IsTransitionInvariantFun D ϕ f)
    {Λ : Finset X} (hcard : 2 ≤ Λ.card) :
    exactSupportComponent s₀ f Λ = 0 := by
  classical
  obtain ⟨k, _, hfk⟩ := (isUniform_iff_nat D f).mp hf
  suffices hmain : ∀ m : ℕ, ∀ Λ : Finset X, Λ.card = m → 2 ≤ m →
      exactSupportComponent s₀ f Λ = 0 from hmain Λ.card Λ rfl hcard
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro Λ hΛ_card hcard
    obtain ⟨Λ', hΛ'_card, hΛ'_diam⟩ := exists_finset_card_eq_and_diam_gt hD hcard k
    have hcomp_Λ' : exactSupportComponent s₀ f Λ' = 0 := hfk Λ' hΛ'_diam
    let B : Finset X := Λ ∪ Λ'
    have hcard_eq : (B \ Λ).card = (B \ Λ').card := by
      have h1 : (B \ Λ).card + Λ.card = B.card :=
        Finset.card_sdiff_add_card_eq_card Finset.subset_union_left
      have h2 : (B \ Λ').card + Λ'.card = B.card :=
        Finset.card_sdiff_add_card_eq_card Finset.subset_union_right
      omega
    let e_comp : ↥(B \ Λ) ≃ ↥(B \ Λ') := Finset.equivOfCardEq hcard_eq
    let e_core : ↥Λ ≃ ↥Λ' := Finset.equivOfCardEq (hΛ_card.trans hΛ'_card.symm)
    let σ : Equiv.Perm B :=
      { toFun := fun b ↦
          if hb : b.1 ∈ Λ then
            ⟨(e_core ⟨b.1, hb⟩).1, Finset.mem_union_right _ (e_core ⟨b.1, hb⟩).2⟩
          else
            ⟨(e_comp ⟨b.1, Finset.mem_sdiff.mpr ⟨b.2, hb⟩⟩).1,
              (Finset.mem_sdiff.mp (e_comp ⟨b.1, Finset.mem_sdiff.mpr ⟨b.2, hb⟩⟩).2).1⟩
        invFun := fun b ↦
          if hb : b.1 ∈ Λ' then
            ⟨(e_core.symm ⟨b.1, hb⟩).1, Finset.mem_union_left _ (e_core.symm ⟨b.1, hb⟩).2⟩
          else
            ⟨(e_comp.symm ⟨b.1, Finset.mem_sdiff.mpr ⟨b.2, hb⟩⟩).1,
              (Finset.mem_sdiff.mp (e_comp.symm ⟨b.1, Finset.mem_sdiff.mpr ⟨b.2, hb⟩⟩).2).1⟩
        left_inv := fun b ↦ by
          by_cases hb : b.1 ∈ Λ
          · have hmem : (e_core ⟨b.1, hb⟩).1 ∈ Λ' := (e_core ⟨b.1, hb⟩).2
            simp [hb, hmem]
          · have hnot : (e_comp ⟨b.1, Finset.mem_sdiff.mpr ⟨b.2, hb⟩⟩).1 ∉ Λ' :=
              (Finset.mem_sdiff.mp (e_comp ⟨b.1, Finset.mem_sdiff.mpr ⟨b.2, hb⟩⟩).2).2
            simp [hb, hnot]
        right_inv := fun b ↦ by
          by_cases hb : b.1 ∈ Λ'
          · have hmem : (e_core.symm ⟨b.1, hb⟩).1 ∈ Λ := (e_core.symm ⟨b.1, hb⟩).2
            simp [hb, hmem]
          · have hnot : (e_comp.symm ⟨b.1, Finset.mem_sdiff.mpr ⟨b.2, hb⟩⟩).1 ∉ Λ :=
              (Finset.mem_sdiff.mp (e_comp.symm ⟨b.1, Finset.mem_sdiff.mpr ⟨b.2, hb⟩⟩).2).2
            simp [hb, hnot] }
    let π : Equiv.Perm X := Equiv.Perm.extendDomain σ (Equiv.refl _)
    have hπ_maps : ∀ x ∈ Λ, π x ∈ Λ' := by
      intro x hx
      have hxB : x ∈ B := Finset.mem_union_left _ hx
      simp [π, Equiv.Perm.extendDomain_apply_subtype _ _ hxB, σ, hx]
    have hπ_symm_maps : ∀ y ∈ Λ', π.symm y ∈ Λ := by
      intro y hy
      have hyB : y ∈ B := Finset.mem_union_right _ hy
      have hsymm_eq : π.symm y = (σ.symm ⟨y, hyB⟩).1 := by
        have h1 : π (σ.symm ⟨y, hyB⟩).1 = y := by
          simp [π, Equiv.Perm.extendDomain_apply_subtype _ _ (σ.symm ⟨y, hyB⟩).2]
        exact π.injective (by simp [h1])
      rw [hsymm_eq]
      simp [σ, hy]
    ext η
    let η₁ : FiniteSupportConfig S X s₀ := restrictFinsetToFinite s₀ Λ η.1
    have hcomp_restrict : exactSupportComponent s₀ f Λ η = exactSupportComponent s₀ f Λ η₁ := by
      apply (exactSupportComponent_isExactSupport s₀ f Λ).1
      intro x hx
      have hx' : x ∈ (Λ : Set X) := hx
      simp [η₁, hx']
    let η'₁ : FiniteSupportConfig S X s₀ :=
      ⟨η₁.1 ∘ π.symm, by
        refine (η₁.2.preimage (π.symm.injective.injOn)).subset fun z hz ↦ ?_
        exact hz⟩
    have hreach := reachable_permute_of_isExchangeable hD.isStronglyConnected hex B σ η'₁.1
    have hcomp_perm : η'₁.1 ∘ π = η₁.1 := by
      ext z
      simp [η'₁]
    rw [hcomp_perm] at hreach
    have hf_eq : f η₁ = f η'₁ := eq_of_isTransitionInvariantFun_of_reachable hinv hreach
    have hη'₁_supp : η'₁.supp ⊆ Λ' := by
      intro y hy
      rw [FiniteSupportConfig.mem_supp_iff] at hy
      have hmem1 : π.symm y ∈ η₁.supp := FiniteSupportConfig.mem_supp_iff.mpr hy
      have hsub1 : η₁.supp ⊆ Λ := by
        intro z hz
        rw [FiniteSupportConfig.mem_supp_iff, restrictFinsetToFinite_coe] at hz
        by_contra hnot
        have hnot' : z ∉ (Λ : Set X) := hnot
        exact hz (restrictConfig_of_notMem hnot')
      have hxΛ : π.symm y ∈ Λ := hsub1 hmem1
      have hmaps := hπ_maps (π.symm y) hxΛ
      simpa using hmaps
    have hexp1 : f η₁ = exactSupportComponent s₀ f Λ η₁ +
        ∑ x ∈ Λ, exactSupportComponent s₀ f {x} η₁ := by
      have hsum := congrFun (exactSupportSum_component s₀ f) η₁
      have hsub1 : η₁.supp ⊆ Λ := by
        intro z hz
        rw [FiniteSupportConfig.mem_supp_iff, restrictFinsetToFinite_coe] at hz
        by_contra hnot
        have hnot' : z ∉ (Λ : Set X) := hnot
        exact hz (restrictConfig_of_notMem hnot')
      rw [← hsum, exactSupportSum_eq_sum_powerset (exactSupportComponent_isExactSupport s₀ f)
        η₁ hsub1]
      have hsplit : Λ.powerset = insert Λ Λ.ssubsets := by
        ext A
        simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_ssubsets]
        exact ⟨fun h ↦ eq_or_ssubset_of_subset h,
          fun h ↦ h.elim (fun e ↦ e ▸ Finset.Subset.rfl) le_of_lt⟩
      rw [hsplit, Finset.sum_insert (by simp)]
      congr 1
      let S1 := Λ.image (fun x ↦ ({x} : Finset X))
      have hS1_sub : S1 ⊆ Λ.ssubsets := by
        intro A hA
        rcases Finset.mem_image.mp hA with ⟨x, hx, rfl⟩
        rw [Finset.mem_ssubsets, Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.singleton_subset_iff.mpr hx, ?_⟩
        intro heq
        rw [← heq, Finset.card_singleton] at hΛ_card
        omega
      rw [← Finset.sum_subset hS1_sub]
      · rw [Finset.sum_image]
        intro x _ y _ heq
        exact Finset.singleton_injective heq
      · intro A hA hnotS1
        have hA_lt : A.card < m := by
          have := Finset.card_lt_card (Finset.mem_ssubsets.mp hA)
          omega
        by_cases hA0 : A = ∅
        · subst hA0
          simp [hnorm]
        · by_cases hA1 : A.card = 1
          · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hA1
            exfalso
            apply hnotS1
            exact Finset.mem_image.mpr ⟨x, Finset.singleton_subset_iff.mp
              (Finset.mem_ssubsets.mp hA).1, rfl⟩
          · have hA2 : 2 ≤ A.card := by
              have hpos : 0 < A.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hA0)
              omega
            rw [ih A.card hA_lt A rfl hA2, Pi.zero_apply]
    have hexp2 : f η'₁ = ∑ y ∈ Λ', exactSupportComponent s₀ f {y} η'₁ := by
      have hsum := congrFun (exactSupportSum_component s₀ f) η'₁
      rw [← hsum, exactSupportSum_eq_sum_powerset (exactSupportComponent_isExactSupport s₀ f)
        η'₁ hη'₁_supp]
      let S1 := Λ'.image (fun y ↦ ({y} : Finset X))
      have hS1_sub : S1 ⊆ Λ'.powerset := by
        intro A hA
        rcases Finset.mem_image.mp hA with ⟨y, hy, rfl⟩
        exact Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hy)
      rw [← Finset.sum_subset hS1_sub]
      · rw [Finset.sum_image]
        intro x _ y _ heq
        exact Finset.singleton_injective heq
      · intro A hA hnotS1
        have hA_sub : A ⊆ Λ' := Finset.mem_powerset.mp hA
        by_cases hA0 : A = ∅
        · subst hA0
          simp [hnorm]
        · by_cases hA1 : A.card = 1
          · obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hA1
            exfalso
            apply hnotS1
            exact Finset.mem_image.mpr ⟨y, Finset.singleton_subset_iff.mp hA_sub, rfl⟩
          · have hA2 : 2 ≤ A.card := by
              have hpos : 0 < A.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hA0)
              omega
            by_cases hA_eq : A = Λ'
            · subst hA_eq
              rw [hcomp_Λ', Pi.zero_apply]
            · have hA_lt : A.card < m := by
                have hlt' : A.card < Λ'.card :=
                  Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hA_sub, hA_eq⟩)
                omega
              rw [ih A.card hA_lt A rfl hA2, Pi.zero_apply]
    have hsingle_sum :
        ∑ x ∈ Λ, exactSupportComponent s₀ f {x} η₁ =
          ∑ y ∈ Λ', exactSupportComponent s₀ f {y} η'₁ := by
      refine Finset.sum_nbij (fun x ↦ π x) hπ_maps (fun _ _ _ _ h ↦ π.injective h) ?_ ?_
      · intro y hy
        exact ⟨π.symm y, Finset.mem_coe.mpr (hπ_symm_maps y hy), by simp⟩
      · intro x hx
        have hagree1 : exactSupportComponent s₀ f {x} η₁ =
            exactSupportComponent s₀ f {x} (singleSiteConfig s₀ x (η₁.1 x)) := by
          apply (exactSupportComponent_isExactSupport s₀ f {x}).1
          intro z hz
          rw [Finset.coe_singleton, Set.mem_singleton_iff] at hz
          subst hz
          simp
        have hagree2 : exactSupportComponent s₀ f {π x} η'₁ =
            exactSupportComponent s₀ f {π x} (singleSiteConfig s₀ (π x) (η₁.1 x)) := by
          apply (exactSupportComponent_isExactSupport s₀ f {π x}).1
          intro z hz
          rw [Finset.coe_singleton, Set.mem_singleton_iff] at hz
          subst hz
          simp [η'₁]
        rw [hagree1, hagree2]
        exact exactSupportComponent_singleton_independent hD.isStronglyConnected hex s₀ hinv
          x (π x) (η₁.1 x)
    rw [hcomp_restrict]
    simp only [Pi.zero_apply]
    linarith

/-- Theorem `thm: main` (and `thm: 1`): Let $(S, \phi)$ be an exchangeable interaction, and
let $(X, E)$ be a connected, locally finite, infinite symmetric digraph. If
$F \in C^0_{\mathrm{unif}}(S^X_{s_0})$ is invariant via transitions of $(S^X, \Phi_E)$, then
there exists a conserved quantity $\xi \in \mathrm{Consv}^\phi(S)$ such that $F = \xi_X$. -/
theorem exists_conservedQuantity_of_isTransitionInvariant {D : Digraph X}
    (hD : IsConnectedLocallyFinite D) [Infinite X] {ϕ : Digraph (S × S)} (hex : IsExchangeable ϕ)
    (s₀ : S) {F : UniformFunctionsModConst S X D s₀} (hinv : IsTransitionInvariant hD ϕ F) :
    ∃ Ξ : ConservedQuantitiesModConst S ϕ,
      conservedModConstToUniform D hD ϕ s₀ Ξ = F := by
  classical
  obtain ⟨rep, hmk, hnorm⟩ := exists_normalized_rep_uniformFunctionsModConst F
  have hrep_inv : IsTransitionInvariantFun D ϕ rep.1 := by
    rw [← isTransitionInvariant_mk_iff hD ϕ rep, hmk]
    exact hinv
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  let ξfun : S → ℝ := fun s ↦ exactSupportComponent s₀ rep.1 {x₀} (singleSiteConfig s₀ x₀ s)
  have hξ_base : ξfun s₀ = 0 := by
    dsimp [ξfun]
    have hsingle_base : singleSiteConfig s₀ x₀ s₀ = baseFiniteConfig s₀ := by
      apply Subtype.ext
      ext z
      by_cases hzx : z = x₀
      · subst hzx
        simp
      · simp [hzx]
    rw [exactSupportComponent_singleton_apply s₀ hnorm x₀ s₀, hsingle_base, hnorm]
  have hrep_eq_sum : rep.1 = uniformlyLocalSum s₀ (siteObservable ξfun) := by
    ext η
    have hsum := congrFun (exactSupportSum_component s₀ rep.1) η
    rw [← hsum, exactSupportSum_def, uniformlyLocalSum_siteObservable_apply]
    let S1 := η.supp.image (fun x ↦ ({x} : Finset X))
    have hS1_sub : S1 ⊆ η.supp.powerset := by
      intro A hA
      rcases Finset.mem_image.mp hA with ⟨x, hx, rfl⟩
      exact Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hx)
    rw [← Finset.sum_subset hS1_sub]
    · rw [Finset.sum_image (fun _ _ _ _ h ↦ Finset.singleton_injective h)]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hagree : exactSupportComponent s₀ rep.1 {x} η =
          exactSupportComponent s₀ rep.1 {x} (singleSiteConfig s₀ x (η.1 x)) := by
        apply (exactSupportComponent_isExactSupport s₀ rep.1 {x}).1
        intro z hz
        rw [Finset.coe_singleton, Set.mem_singleton_iff] at hz
        subst hz
        simp
      rw [hagree,
        exactSupportComponent_singleton_independent hD.isStronglyConnected hex s₀ hrep_inv x x₀ _,
        hξ_base, sub_zero]
    · intro A hA hnotS1
      have hA_sub : A ⊆ η.supp := Finset.mem_powerset.mp hA
      by_cases hA0 : A = ∅
      · subst hA0
        simp [hnorm]
      · by_cases hA1 : A.card = 1
        · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hA1
          exfalso
          apply hnotS1
          exact Finset.mem_image.mpr ⟨x, Finset.singleton_subset_iff.mp hA_sub, rfl⟩
        · have hA2 : 2 ≤ A.card := by
            have hpos : 0 < A.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hA0)
            omega
          rw [exactSupportComponent_eq_zero_of_two_le_card hD hex s₀ rep.2 hnorm hrep_inv hA2,
            Pi.zero_apply]
  have hξ_cons : IsConservedQuantity ϕ ξfun := by
    rw [isConservedQuantity_iff_adj]
    intro s₁ s₂ s'₁ s'₂ hadjϕ
    obtain ⟨u, huv⟩ := Infinite.exists_notMem_finset ({x₀} : Finset X)
    have hux₀ : u ≠ x₀ := by simpa using huv
    have hexists_edge : ∃ x₁ x₂ : X, D.Adj x₁ x₂ ∧ x₁ ≠ x₂ := by
      clear huv hξ_base hrep_eq_sum ξfun rep hmk hnorm hrep_inv hinv F
      have hconn := hD.isStronglyConnected u x₀
      revert hux₀
      induction hconn with
      | refl =>
        intro hux₀
        exact False.elim (hux₀ rfl)
      | @tail a b hab hbx ih =>
        intro hux₀
        by_cases hab' : a = b
        · subst hab'
          exact ih hux₀
        · exact ⟨a, b, hbx, hab'⟩
    obtain ⟨x₁, x₂, hadjD, hx₁₂⟩ := hexists_edge
    let η : FiniteSupportConfig S X s₀ :=
      ⟨Function.update (Function.update (baseConfig s₀) x₁ s₁) x₂ s₂, by
        refine ({x₁, x₂} : Set X).toFinite.subset fun z hz ↦ ?_
        simp only [mem_configSupport_iff, Function.update_apply, baseConfig_apply] at hz
        by_contra hnot
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
        exact hz (by simp [hnot.1, hnot.2])⟩
    let η' : FiniteSupportConfig S X s₀ :=
      ⟨Function.update (Function.update (baseConfig s₀) x₁ s'₁) x₂ s'₂, by
        refine ({x₁, x₂} : Set X).toFinite.subset fun z hz ↦ ?_
        simp only [mem_configSupport_iff, Function.update_apply, baseConfig_apply] at hz
        by_contra hnot
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
        exact hz (by simp [hnot.1, hnot.2])⟩
    have hadj_cfg : (transitionDigraph D ϕ).Adj η.1 η'.1 := by
      refine ⟨x₁, x₂, hadjD, ?_, ?_⟩
      · simpa [η, η', hx₁₂, Ne.symm hx₁₂] using hadjϕ
      · intro z hzx₁ hzx₂
        simp [η, η', hzx₁, hzx₂]
    have hinv_eq : rep.1 η' = rep.1 η := sub_eq_zero.mp (hrep_inv η η' hadj_cfg)
    rw [hrep_eq_sum] at hinv_eq
    have hη_supp : η.supp ⊆ {x₁, x₂} := by
      intro z hz
      rw [FiniteSupportConfig.mem_supp_iff] at hz
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hnot
      push Not at hnot
      exact hz (by simp [η, hnot.1, hnot.2])
    have hη'_supp : η'.supp ⊆ {x₁, x₂} := by
      intro z hz
      rw [FiniteSupportConfig.mem_supp_iff] at hz
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hnot
      push Not at hnot
      exact hz (by simp [η', hnot.1, hnot.2])
    have hsum1 : uniformlyLocalSum s₀ (siteObservable ξfun) η = ξfun s₁ + ξfun s₂ := by
      rw [uniformlyLocalSum_siteObservable_apply]
      have hsub : ∑ z ∈ η.supp, (ξfun (η.1 z) - ξfun s₀) =
          ∑ z ∈ ({x₁, x₂} : Finset X), (ξfun (η.1 z) - ξfun s₀) := by
        refine Finset.sum_subset hη_supp ?_
        intro z _ hznot
        rw [FiniteSupportConfig.mem_supp_iff, not_not] at hznot
        simp [hznot]
      rw [hsub, Finset.sum_pair hx₁₂]
      simp [η, hx₁₂, hξ_base]
    have hsum2 : uniformlyLocalSum s₀ (siteObservable ξfun) η' = ξfun s'₁ + ξfun s'₂ := by
      rw [uniformlyLocalSum_siteObservable_apply]
      have hsub : ∑ z ∈ η'.supp, (ξfun (η'.1 z) - ξfun s₀) =
          ∑ z ∈ ({x₁, x₂} : Finset X), (ξfun (η'.1 z) - ξfun s₀) := by
        refine Finset.sum_subset hη'_supp ?_
        intro z _ hznot
        rw [FiniteSupportConfig.mem_supp_iff, not_not] at hznot
        simp [hznot]
      rw [hsub, Finset.sum_pair hx₁₂]
      simp [η', hx₁₂, hξ_base]
    linarith
  refine ⟨Submodule.Quotient.mk ⟨ξfun, hξ_cons⟩, ?_⟩
  rw [conservedModConstToUniform_mk, conservedUniformSum_def, uniformlyLocalSumModConst_def, ← hmk]
  congr 1
  exact Subtype.ext hrep_eq_sum.symm

end MainTheoremProof

end Papers.arxiv_2408_12886
