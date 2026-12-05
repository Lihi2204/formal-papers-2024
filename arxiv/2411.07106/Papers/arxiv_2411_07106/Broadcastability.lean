module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Schmid, Stephan Felber, Hugo
   Rincon-Galeana, "Topological Characterization of Stabilizing Consensus", arXiv:2411.07106
   (v1), https://arxiv.org/abs/2411.07106. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07106.Topologies
public import Papers.arxiv_2411_07106.Models
public import Papers.arxiv_2411_07106.StabilizingChar
public import Mathlib.Topology.Connected.Basic
import Mathlib.Data.Finset.Max

/-!
# Broadcastability, Set Diameter, Strong Validity, and Empty-Kernel Impossibility

Sections 6 and 7.2.2 of the paper: broadcastable execution sets (`def:broadcastability`),
distance-function set diameter (`def:diameterset`), constancy of the broadcaster's initial value
and `≤ 1/2` diameter bounds on connected broadcastable sets (`lem:broadcastablediameter`, proved
in both the intrinsic premetric topology on `A` and for open connected sets in `nonunifTopology`),
strong decision sets (`def:strong`, `eq:Sigmavp`), equivalence of weak and strong stabilizing
consensus (`cor:weakisstrong`) for `|V| ≤ 2` on any `SystemModel` and for arbitrary `V`
on `maHOSystem`, and the empty-kernel impossibility theorem for IIA systems and synchronous
message adversaries (`§7.2.2`) (under standard Lean axioms).
(Note: `lem:broadcastableCCs`, `cor:broadcastablePS`, the unguarded subspace form of
`lem:broadcastablediameter`, and the literal `"Proper"` phrasing / non-IIA multi-valued direction
of `cor:weakisstrong` have errata formalized here, in `LLProperties.lean`, and in
`ErrataCounterexamples.lean`, documented in `README.md#formalization-notes`.)
-/

public section

namespace Papers.arxiv_2411_07106

open Filter Function Set
open scoped Topology

section Diameter

/-- Diameter `d(A) = sup { d x y | x, y ∈ A }` of a set `A` (`def:diameterset`). -/
noncomputable def execDiameter {X : Type*} (d : X → X → ℝ) (A : Set X) : ℝ :=
  sSup {r : ℝ | ∃ x ∈ A, ∃ y ∈ A, d x y = r}

/-- Definitional unfolding of `execDiameter`. -/
theorem execDiameter_def {X : Type*} (d : X → X → ℝ) (A : Set X) :
    execDiameter d A = sSup {r : ℝ | ∃ x ∈ A, ∃ y ∈ A, d x y = r} := by rfl

/-- Nonnegativity of `execDiameter` when `d` is nonnegative. -/
theorem execDiameter_nonneg {X : Type*} {d : X → X → ℝ} (hd : ∀ x y, 0 ≤ d x y)
    (A : Set X) : 0 ≤ execDiameter d A := by
  rw [execDiameter_def]
  exact Real.sSup_nonneg fun _ ⟨x, _, y, _, h⟩ ↦ h ▸ hd x y

/-- Pairwise distance bound `d x y ≤ execDiameter d A` for bounded-above distances on `A`. -/
theorem le_execDiameter_of_mem {X : Type*} {d : X → X → ℝ} {A : Set X} {B : ℝ}
    (hB : ∀ x ∈ A, ∀ y ∈ A, d x y ≤ B) {x y : X} (hx : x ∈ A) (hy : y ∈ A) :
    d x y ≤ execDiameter d A := by
  rw [execDiameter_def]
  exact le_csSup ⟨B, fun _ ⟨a, ha, b, hb, h⟩ ↦ h ▸ hB a ha b hb⟩ ⟨x, hx, y, hy, rfl⟩

/-- Upper bound criterion for `execDiameter`. -/
theorem execDiameter_le_of_bdd {X : Type*} {d : X → X → ℝ} {A : Set X} {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ x ∈ A, ∀ y ∈ A, d x y ≤ B) : execDiameter d A ≤ B := by
  rw [execDiameter_def]
  by_cases hAne : A.Nonempty
  · obtain ⟨x, hx⟩ := hAne
    exact csSup_le ⟨d x x, x, hx, x, hx, rfl⟩ fun _ ⟨a, ha, b, hb, h⟩ ↦ h ▸ hB a ha b hb
  · rw [Set.not_nonempty_iff_eq_empty] at hAne
    have heq : {r : ℝ | ∃ x ∈ A, ∃ y ∈ A, d x y = r} = ∅ := by ext r; simp [hAne]
    simpa [heq] using hB0

/-- Monotonicity of `execDiameter` for nonnegative distance functions bounded on `A`. -/
theorem execDiameter_mono_dist {X : Type*} {d₁ d₂ : X → X → ℝ} (hd₁ : ∀ x y, 0 ≤ d₁ x y)
    (hle : ∀ x y, d₁ x y ≤ d₂ x y) {A : Set X} {B : ℝ} (hB : ∀ x ∈ A, ∀ y ∈ A, d₂ x y ≤ B) :
    execDiameter d₁ A ≤ execDiameter d₂ A :=
  execDiameter_le_of_bdd (execDiameter_nonneg (fun x y ↦ (hd₁ x y).trans (hle x y)) A)
    fun x hx y hy ↦ (hle x y).trans (le_execDiameter_of_mem hB hx hy)

end Diameter

namespace SystemModel

theorem viewDist_le_half_of_configViewDist_zero {P C V : Type*} (M : SystemModel P C V)
    {p : P} {γ δ : ℕ → C} (h0 : M.configViewDist p (γ 0) (δ 0) = 0) :
    M.viewDist p γ δ ≤ 1 / 2 := by
  classical
  rw [viewDist_apply, Metric.sequenceMinDist_apply]
  split_ifs with h
  · have hpos : 1 ≤ Nat.find h := by
      by_contra hlt
      have hz : Nat.find h = 0 := by omega
      have hspec := Nat.find_spec h
      rw [hz, h0] at hspec
      exact lt_irrefl 0 hspec
    have hpow : (2 : ℝ) ^ (-(Nat.find h : ℤ)) ≤ (2 : ℝ) ^ (-1 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact hpow.trans_eq (by norm_num)
  · norm_num

end SystemModel

namespace HOSystem

section Broadcastability

variable {P C V : Type*} (H : HOSystem P C V)

/-- A subset `A` of admissible executions is broadcastable by `p` (`def:broadcastability`) if in
every `γ ∈ A`, every permanently obedient process in `γ` eventually hears from `p`. -/
def IsBroadcastableBy (A : Set H.toSystemModel.admissible) (p : P) : Prop :=
  ∀ γ ∈ A, ∀ q ∈ H.toSystemModel.obExec γ.1, p ∈ H.hoExec γ.1 q

/-- Definitional unfolding of `IsBroadcastableBy`. -/
theorem isBroadcastableBy_def (A : Set H.toSystemModel.admissible) (p : P) :
    H.IsBroadcastableBy A p =
      (∀ γ ∈ A, ∀ q ∈ H.toSystemModel.obExec γ.1, p ∈ H.hoExec γ.1 q) := by rfl

/-- Characterization of `IsBroadcastableBy`. -/
@[simp, grind =]
theorem isBroadcastableBy_iff {A : Set H.toSystemModel.admissible} {p : P} :
    H.IsBroadcastableBy A p ↔
      ∀ γ ∈ A, ∀ q ∈ H.toSystemModel.obExec γ.1, p ∈ H.hoExec γ.1 q := by rfl

/-- Equivalence between `IsBroadcastableBy A p` and `p ∈ broadcasters γ` on `A`. -/
theorem isBroadcastableBy_iff_mem_broadcasters {A : Set H.toSystemModel.admissible} {p : P} :
    H.IsBroadcastableBy A p ↔ ∀ γ ∈ A, p ∈ H.broadcasters γ.1 := by
  simp [isBroadcastableBy_iff, HOSystem.mem_broadcasters_iff]

/-- A set `A` is broadcastable if it is broadcastable by some process `p`. -/
def IsBroadcastable (A : Set H.toSystemModel.admissible) : Prop :=
  ∃ p : P, H.IsBroadcastableBy A p

/-- Definitional unfolding of `IsBroadcastable`. -/
theorem isBroadcastable_def (A : Set H.toSystemModel.admissible) :
    H.IsBroadcastable A = ∃ p : P, H.IsBroadcastableBy A p := by rfl

private theorem exists_radius_initVal_eq_of_mem_broadcasters [Finite P]
    {α : H.toSystemModel.admissible} {p : P} (hbc : p ∈ H.broadcasters α.1) :
    ∃ r : ℝ, 0 < r ∧ ∀ β : H.toSystemModel.admissible,
      H.toSystemModel.nonunifDist α.1 β.1 < r →
      H.toSystemModel.execInitVal β.1 p = H.toSystemModel.execInitVal α.1 p := by
  classical
  rw [HOSystem.mem_broadcasters_iff] at hbc
  let F : Finset P := (Set.toFinite (H.toSystemModel.obExec α.1)).toFinset
  let tq : P → ℕ := fun q ↦ if hq : q ∈ H.toSystemModel.obExec α.1 then
    Classical.choose ((mem_hoExec_iff H).mp (hbc q hq)) else 0
  let T := max 1 (F.sup tq)
  have hT : ∀ q ∈ H.toSystemModel.obExec α.1, p ∈ H.ho q (α.1 T) := fun q hq ↦ by
    have hspec := Classical.choose_spec ((mem_hoExec_iff H).mp (hbc q hq))
    have hle : tq q ≤ T := le_trans (Finset.le_sup ((Set.Finite.mem_toFinset _).mpr hq))
      (le_max_right 1 _)
    simp only [tq, hq, ↓reduceDIte] at hle
    exact H.ho_mono α.1 α.2 q hle hspec
  have hpow1 : (2 : ℝ) ^ (-(T : ℤ)) ≤ 1 :=
    (zpow_le_zpow_right₀ (by norm_num) (by omega : -(T : ℤ) ≤ 0)).trans_eq (zpow_zero 2)
  refine ⟨(2 : ℝ) ^ (-(T : ℤ)), zpow_pos (by norm_num) _, fun β hβ ↦ ?_⟩
  obtain ⟨q, ⟨hqα, _⟩, hdist⟩ := (H.toSystemModel.nonunifDist_lt_iff hpow1).mp hβ
  obtain ⟨hind, _, _⟩ :=
    (H.toSystemModel.viewDist_lt_inv_two_pow_iff q α.1 β.1 T).mp hdist T le_rfl
  exact (H.execInitVal_eq_of_mem_ho α.2 β.2 (hT q hqα) hind).symm

/-- `lem:broadcastablediameter` in the intrinsic premetric topology on `A` induced by
`nonunifDist`: if `A` is connected in `weakMetricTopology (nonunifDist|_A)` and broadcastable by
`p`, then `p`'s initial value is constant across `A`. -/
theorem execInitVal_eq_of_isConnected_weakMetricSubtype_isBroadcastableBy [Finite P]
    {A : Set H.toSystemModel.admissible}
    (hconn : @PreconnectedSpace A
      (Metric.weakMetricTopology fun α β : A ↦ H.toSystemModel.nonunifDist α.1.1 β.1.1))
    {p : P} (hbc : H.IsBroadcastableBy A p) {γ δ : H.toSystemModel.admissible}
    (hγ : γ ∈ A) (hδ : δ ∈ A) :
    H.toSystemModel.execInitVal γ.1 p = H.toSystemModel.execInitVal δ.1 p := by
  let _inst : TopologicalSpace A :=
    Metric.weakMetricTopology fun α β : A ↦ H.toSystemModel.nonunifDist α.1.1 β.1.1
  let v₀ := H.toSystemModel.execInitVal γ.1 p
  let S : Set A := {α : A | H.toSystemModel.execInitVal α.1.1 p = v₀}
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_weakMetricTopology_iff]
    intro α hα
    obtain ⟨r, hr, hball⟩ := H.exists_radius_initVal_eq_of_mem_broadcasters
      ((H.isBroadcastableBy_iff_mem_broadcasters).mp hbc α.1 α.2)
    refine ⟨r, hr, fun β hβ ↦ ?_⟩
    exact (hball β.1 (QuasiUniformity.mem_forwardOpenBall.mp hβ)).trans hα
  have hSc_open : IsOpen Sᶜ := by
    rw [Metric.isOpen_weakMetricTopology_iff]
    intro α hα
    obtain ⟨r, hr, hball⟩ := H.exists_radius_initVal_eq_of_mem_broadcasters
      ((H.isBroadcastableBy_iff_mem_broadcasters).mp hbc α.1 α.2)
    refine ⟨r, hr, fun β hβ hmem ↦ hα ?_⟩
    exact (hball β.1 (QuasiUniformity.mem_forwardOpenBall.mp hβ)).symm.trans hmem
  have hS_univ : S = Set.univ :=
    IsClopen.eq_univ ⟨isOpen_compl_iff.mp hSc_open, hS_open⟩ ⟨⟨γ, hγ⟩, rfl⟩
  have hδS : (⟨δ, hδ⟩ : A) ∈ S := hS_univ ▸ Set.mem_univ _
  exact hδS.symm

/-- `lem:broadcastablediameter` for any open connected subset `A` of `H.toSystemModel.admissible`
in `nonunifTopology`. -/
theorem execInitVal_eq_of_isConnected_isOpen_isBroadcastableBy [Finite P]
    {A : Set H.toSystemModel.admissible}
    (hopen : @IsOpen H.toSystemModel.admissible H.toSystemModel.nonunifTopology A)
    (hconn : @IsConnected H.toSystemModel.admissible H.toSystemModel.nonunifTopology A)
    {p : P} (hbc : H.IsBroadcastableBy A p) {γ δ : H.toSystemModel.admissible}
    (hγ : γ ∈ A) (hδ : δ ∈ A) :
    H.toSystemModel.execInitVal γ.1 p = H.toSystemModel.execInitVal δ.1 p := by
  let _inst : TopologicalSpace H.toSystemModel.admissible := H.toSystemModel.nonunifTopology
  let v₀ := H.toSystemModel.execInitVal γ.1 p
  let W₁ : Set H.toSystemModel.admissible :=
    {α ∈ A | H.toSystemModel.execInitVal α.1 p = v₀}
  let W₂ : Set H.toSystemModel.admissible :=
    {α ∈ A | H.toSystemModel.execInitVal α.1 p ≠ v₀}
  have hW₁ : @IsOpen H.toSystemModel.admissible H.toSystemModel.nonunifTopology W₁ := by
    rw [SystemModel.nonunifTopology_def, Metric.isOpen_weakMetricTopology_iff]
    intro α hα
    rw [SystemModel.nonunifTopology_def] at hopen
    obtain ⟨r₁, hr₁, hb₁⟩ := (Metric.isOpen_weakMetricTopology_iff.mp hopen) α hα.1
    obtain ⟨r₂, hr₂, hb₂⟩ := H.exists_radius_initVal_eq_of_mem_broadcasters
      ((H.isBroadcastableBy_iff_mem_broadcasters).mp hbc α hα.1)
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun β hβ ↦ ?_⟩
    rw [QuasiUniformity.mem_forwardOpenBall] at hβ
    exact ⟨hb₁ (lt_of_lt_of_le hβ (min_le_left _ _)),
      (hb₂ β (lt_of_lt_of_le hβ (min_le_right _ _))).trans hα.2⟩
  have hW₂ : @IsOpen H.toSystemModel.admissible H.toSystemModel.nonunifTopology W₂ := by
    rw [SystemModel.nonunifTopology_def, Metric.isOpen_weakMetricTopology_iff]
    intro α hα
    rw [SystemModel.nonunifTopology_def] at hopen
    obtain ⟨r₁, hr₁, hb₁⟩ := (Metric.isOpen_weakMetricTopology_iff.mp hopen) α hα.1
    obtain ⟨r₂, hr₂, hb₂⟩ := H.exists_radius_initVal_eq_of_mem_broadcasters
      ((H.isBroadcastableBy_iff_mem_broadcasters).mp hbc α hα.1)
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun β hβ ↦ ?_⟩
    rw [QuasiUniformity.mem_forwardOpenBall] at hβ
    exact ⟨hb₁ (lt_of_lt_of_le hβ (min_le_left _ _)), fun hEq ↦
      hα.2 ((hb₂ β (lt_of_lt_of_le hβ (min_le_right _ _))).symm.trans hEq)⟩
  have hsub : A ⊆ W₁ ∪ W₂ := fun α hα ↦ by
    by_cases hEq : H.toSystemModel.execInitVal α.1 p = v₀
    · exact Or.inl ⟨hα, hEq⟩
    · exact Or.inr ⟨hα, hEq⟩
  have hdisj : A ∩ (W₁ ∩ W₂) = ∅ := by
    ext α; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and, W₁, W₂]
    exact fun _ h₁ h₂ ↦ h₂.2 h₁.2
  rcases (isPreconnected_iff_subset_of_disjoint.mp hconn.isPreconnected)
      W₁ W₂ hW₁ hW₂ hsub hdisj with hA₁ | hA₂
  · exact (hA₁ hδ).2.symm
  · exact False.elim ((hA₂ hγ).2 rfl)

/-- Diameter bound `d_p(A) ≤ 1/2` (`lem:broadcastablediameter`) from constancy of `I_p` on `A`
together with round-0 local-view determinacy and round-0 obedience of `p`. -/
theorem execDiameter_viewDist_le_half_of_initVal_eq {A : Set H.toSystemModel.admissible} {p : P}
    (hconst : ∀ γ ∈ A, ∀ δ ∈ A,
      H.toSystemModel.execInitVal γ.1 p = H.toSystemModel.execInitVal δ.1 p)
    (hob0 : ∀ γ ∈ A, p ∈ H.ob (γ.1 0))
    (h0 : ∀ γ ∈ A, ∀ δ ∈ A,
      H.toSystemModel.execInitVal γ.1 p = H.toSystemModel.execInitVal δ.1 p →
      H.indist p (γ.1 0) (δ.1 0)) :
    execDiameter (fun γ δ : H.toSystemModel.admissible ↦
      H.toSystemModel.viewDist p γ.1 δ.1) A ≤ 1 / 2 := by
  refine execDiameter_le_of_bdd (by norm_num) fun γ hγ δ hδ ↦ ?_
  refine H.toSystemModel.viewDist_le_half_of_configViewDist_zero ?_
  exact (H.toSystemModel.configViewDist_eq_zero_iff p (γ.1 0) (δ.1 0)).mpr
    ⟨h0 γ hγ δ hδ (hconst γ hγ δ hδ), hob0 γ hγ, hob0 δ hδ⟩

/-- Diameter ordering `dunif(A) ≤ d_p(A)` (`lem:broadcastablediameter`). -/
theorem execDiameter_unifDist_le_viewDist
    (A : Set H.toSystemModel.admissible) (p : P) :
    execDiameter (fun γ δ : H.toSystemModel.admissible ↦
      H.toSystemModel.unifDist γ.1 δ.1) A ≤
    execDiameter (fun γ δ : H.toSystemModel.admissible ↦
      H.toSystemModel.viewDist p γ.1 δ.1) A :=
  execDiameter_mono_dist
    (fun γ δ : H.toSystemModel.admissible ↦ H.toSystemModel.unifDist_nonneg γ.1 δ.1)
    (fun γ δ : H.toSystemModel.admissible ↦ H.toSystemModel.unifDist_le_viewDist p γ.1 δ.1)
    (fun γ _ δ _ ↦ H.toSystemModel.viewDist_le_one p γ.1 δ.1)

/-- Diameter bound `dnonunif(A) ≤ 1/2` (`lem:broadcastablediameter`) from constancy of `I_p` on
`A`, permanent obedience of `p` on `A`, and round-0 local-view determinacy. -/
theorem execDiameter_nonunifDist_le_half_of_initVal_eq {A : Set H.toSystemModel.admissible}
    {p : P}
    (hconst : ∀ γ ∈ A, ∀ δ ∈ A,
      H.toSystemModel.execInitVal γ.1 p = H.toSystemModel.execInitVal δ.1 p)
    (hob : ∀ γ ∈ A, p ∈ H.toSystemModel.obExec γ.1)
    (h0 : ∀ γ ∈ A, ∀ δ ∈ A,
      H.toSystemModel.execInitVal γ.1 p = H.toSystemModel.execInitVal δ.1 p →
      H.indist p (γ.1 0) (δ.1 0)) :
    execDiameter (fun γ δ : H.toSystemModel.admissible ↦
      H.toSystemModel.nonunifDist γ.1 δ.1) A ≤ 1 / 2 := by
  refine execDiameter_le_of_bdd (by norm_num) fun γ hγ δ hδ ↦ ?_
  refine (H.toSystemModel.nonunifDist_le_viewDist ⟨hob γ hγ, hob δ hδ⟩).trans ?_
  refine H.toSystemModel.viewDist_le_half_of_configViewDist_zero ?_
  exact (H.toSystemModel.configViewDist_eq_zero_iff p (γ.1 0) (δ.1 0)).mpr
    ⟨h0 γ hγ δ hδ (hconst γ hγ δ hδ),
      H.toSystemModel.obExec_subset_ob γ.1 0 (hob γ hγ),
      H.toSystemModel.obExec_subset_ob δ.1 0 (hob δ hδ)⟩

/-- In a synchronous message adversary (`maHOSystem`), any `A` broadcastable by `p` and
connected in `weakMetricTopology (nonunifDist|_A)` satisfies `dunif(A) ≤ d_p(A) ≤ 1/2` and
`dnonunif(A) ≤ 1/2` (`lem:broadcastablediameter`). -/
theorem maHOSystem_diameter_bounds_of_isConnected_weakMetricSubtype [Finite P] [Nonempty P]
    {MA : Set (CommPattern P)} {A : Set (maHOSystem P V MA).toSystemModel.admissible}
    (hconn : @PreconnectedSpace A (Metric.weakMetricTopology fun α β : A ↦
      (maHOSystem P V MA).toSystemModel.nonunifDist α.1.1 β.1.1))
    {p : P} (hbc : (maHOSystem P V MA).IsBroadcastableBy A p) :
    execDiameter (fun γ δ ↦ (maSystemModel P V MA).unifDist γ.1 δ.1) A ≤
        execDiameter (fun γ δ ↦ (maSystemModel P V MA).viewDist p γ.1 δ.1) A ∧
      execDiameter (fun γ δ ↦ (maSystemModel P V MA).viewDist p γ.1 δ.1) A ≤ 1 / 2 ∧
      execDiameter (fun γ δ ↦ (maSystemModel P V MA).nonunifDist γ.1 δ.1) A ≤ 1 / 2 := by
  let H := maHOSystem P V MA
  have hconst : ∀ γ ∈ A, ∀ δ ∈ A,
      H.toSystemModel.execInitVal γ.1 p = H.toSystemModel.execInitVal δ.1 p :=
    fun γ hγ δ hδ ↦ H.execInitVal_eq_of_isConnected_weakMetricSubtype_isBroadcastableBy hconn hbc
      hγ hδ
  have h0 : ∀ γ ∈ A, ∀ δ ∈ A,
      H.toSystemModel.execInitVal γ.1 p = H.toSystemModel.execInitVal δ.1 p →
      H.indist p (γ.1 0) (δ.1 0) := by
    intro γ _ δ _ hEq
    have hγm : γ.1 ∈ (maSystemModel P V MA).admissible := by
      simpa [H, maHOSystem_toSystemModel] using γ.2
    have hδm : δ.1 ∈ (maSystemModel P V MA).admissible := by
      simpa [H, maHOSystem_toSystemModel] using δ.2
    obtain ⟨I₁, G₁, _, hγeq⟩ := (maSystemModel_admissible_iff).mp hγm
    obtain ⟨I₂, G₂, _, hδeq⟩ := (maSystemModel_admissible_iff).mp hδm
    have hIeq : I₁ p = I₂ p := by
      simpa [H, maHOSystem_toSystemModel, hγeq, hδeq] using hEq
    have hind_eq := congrFun (congrFun (congrFun (congrArg SystemModel.indist
      (maHOSystem_toSystemModel P V MA)) p) (γ.1 0)) (δ.1 0)
    dsimp only [H]
    rw [hind_eq, hγeq, hδeq, maSystemModel_indist_iff]
    simp only [localView_syncExec, syncLocalView_zero, hIeq]
  have h1 := H.execDiameter_unifDist_le_viewDist A p
  have h2 := H.execDiameter_viewDist_le_half_of_initVal_eq hconst
    (fun γ _ ↦ by simp [H]) h0
  have h3 := H.execDiameter_nonunifDist_le_half_of_initVal_eq hconst
    (fun γ _ ↦ by simp [H, maHOSystem_toSystemModel]) h0
  have hu : (fun γ δ : H.toSystemModel.admissible ↦ H.toSystemModel.unifDist γ.1 δ.1) =
      fun γ δ ↦ (maSystemModel P V MA).unifDist γ.1 δ.1 := by
    funext γ δ; exact congrFun (congrFun (congrArg SystemModel.unifDist
      (maHOSystem_toSystemModel P V MA)) γ.1) δ.1
  have hv : (fun γ δ : H.toSystemModel.admissible ↦ H.toSystemModel.viewDist p γ.1 δ.1) =
      fun γ δ ↦ (maSystemModel P V MA).viewDist p γ.1 δ.1 := by
    funext γ δ; exact congrFun (congrFun (congrArg (fun M ↦ SystemModel.viewDist M p)
      (maHOSystem_toSystemModel P V MA)) γ.1) δ.1
  have hn : (fun γ δ : H.toSystemModel.admissible ↦ H.toSystemModel.nonunifDist γ.1 δ.1) =
      fun γ δ ↦ (maSystemModel P V MA).nonunifDist γ.1 δ.1 := by
    funext γ δ; exact congrFun (congrFun (congrArg SystemModel.nonunifDist
      (maHOSystem_toSystemModel P V MA)) γ.1) δ.1
  rw [hu, hv] at h1
  rw [hv] at h2
  rw [hn] at h3
  exact ⟨h1, h2, h3⟩

end Broadcastability

section StrongDecisionSets

variable {P C V : Type*}

/-- Strong validity property for a decision-set family `part : V → Set M.admissible`: every
execution in `part v` has some process starting with input `v` (`def:strong`). -/
def HasStrongValidityPartition (H : HOSystem P C V)
    (part : V → Set H.toSystemModel.admissible) : Prop :=
  ∀ v : V, ∀ γ ∈ part v, ∃ p : P, H.toSystemModel.execInitVal γ.1 p = v

/-- Canonical strong decision-set structure (`def:strong`, `eq:Sigmavp`): each decision set
`part v` splits into its `nonunifTopology`-connected components
`Σ_γ = connectedComponentIn (part v) γ`, each assigned a common broadcaster `b γ` broadcastable
across `Σ_γ` with constant initial value `I_{b γ} = v`, so
`part v = ⋃ p, ⋃ {Σ_γ | b γ = p ∧ I_p γ = v}`. -/
def IsStrongDecisionSets (H : HOSystem P C V)
    (part : V → Set H.toSystemModel.admissible) : Prop :=
  ∃ b : H.toSystemModel.admissible → P,
    (∀ v : V, ∀ γ ∈ part v,
      H.IsBroadcastableBy
        (@connectedComponentIn H.toSystemModel.admissible H.toSystemModel.nonunifTopology
          (part v) γ)
        (b γ) ∧
      ∀ α ∈ @connectedComponentIn H.toSystemModel.admissible H.toSystemModel.nonunifTopology
        (part v) γ,
        b α = b γ ∧ H.toSystemModel.execInitVal α.1 (b γ) = v) ∧
    ∀ v : V, part v =
      ⋃ p : P, ⋃ γ ∈ {α ∈ part v | b α = p ∧ H.toSystemModel.execInitVal α.1 p = v},
        @connectedComponentIn H.toSystemModel.admissible H.toSystemModel.nonunifTopology
          (part v) γ

/-- Every `IsStrongDecisionSets` family satisfies `HasStrongValidityPartition`. -/
theorem IsStrongDecisionSets.hasStrongValidityPartition {H : HOSystem P C V}
    {part : V → Set H.toSystemModel.admissible} (h : H.IsStrongDecisionSets part) :
    H.HasStrongValidityPartition part := by
  let _inst : TopologicalSpace H.toSystemModel.admissible := H.toSystemModel.nonunifTopology
  obtain ⟨b, hcomp, _⟩ := h
  intro v γ hγ
  exact ⟨b γ, ((hcomp v γ hγ).2 γ (mem_connectedComponentIn hγ)).2⟩

/-- Component-wise characterization of `IsStrongDecisionSets` for a pairwise-disjoint decision-set
family `part`. -/
theorem isStrongDecisionSets_iff_forall_component (H : HOSystem P C V) [Nonempty P]
    {part : V → Set H.toSystemModel.admissible} (hdisj : Pairwise (Disjoint on part)) :
    H.IsStrongDecisionSets part ↔
      ∀ v : V, ∀ γ ∈ part v, ∃ p : P,
        H.IsBroadcastableBy
          (@connectedComponentIn H.toSystemModel.admissible
            H.toSystemModel.nonunifTopology (part v) γ) p ∧
        ∀ α ∈ @connectedComponentIn H.toSystemModel.admissible
          H.toSystemModel.nonunifTopology (part v) γ,
          H.toSystemModel.execInitVal α.1 p = v := by
  classical
  let _inst : TopologicalSpace H.toSystemModel.admissible := H.toSystemModel.nonunifTopology
  constructor
  · rintro ⟨b, hcomp, _⟩ v γ hγ
    exact ⟨b γ, (hcomp v γ hγ).1, fun α hα ↦ ((hcomp v γ hγ).2 α hα).2⟩
  · intro h
    let compB (S : Set H.toSystemModel.admissible) (v : V) : P :=
      if hS : ∃ p : P, H.IsBroadcastableBy S p ∧
          ∀ α ∈ S, H.toSystemModel.execInitVal α.1 p = v
      then Classical.choose hS
      else Classical.arbitrary P
    have hcompB_spec : ∀ S v,
        (∃ p : P, H.IsBroadcastableBy S p ∧
          ∀ α ∈ S, H.toSystemModel.execInitVal α.1 p = v) →
        H.IsBroadcastableBy S (compB S v) ∧
          ∀ α ∈ S, H.toSystemModel.execInitVal α.1 (compB S v) = v := by
      intro S v hexS
      dsimp only [compB]
      rw [dite_eq_left_of_eq_true (eq_true hexS)]
      exact Classical.choose_spec hexS
    let b : H.toSystemModel.admissible → P := fun α ↦
      if hα : ∃ v : V, α ∈ part v then
        let v := Classical.choose hα
        compB (connectedComponentIn (part v) α) v
      else Classical.arbitrary P
    have hb_eq : ∀ v (α : H.toSystemModel.admissible), α ∈ part v →
        b α = compB (connectedComponentIn (part v) α) v := by
      intro v α hα
      have hex : ∃ w, α ∈ part w := ⟨v, hα⟩
      have hvw : Classical.choose hex = v := by
        by_contra hne
        exact (Set.disjoint_left.mp (hdisj hne)) (Classical.choose_spec hex) hα
      dsimp only [b]
      rw [dite_eq_left_of_eq_true (eq_true hex)]
      exact congrArg (fun w ↦ compB (connectedComponentIn (part w) α) w) hvw
    refine ⟨b, fun v γ hγ ↦ ?_, fun v ↦ Set.Subset.antisymm (fun γ hγ ↦ ?_) (fun γ hγ ↦ ?_)⟩
    · have hexS : ∃ p : P, H.IsBroadcastableBy (connectedComponentIn (part v) γ) p ∧
          ∀ α ∈ connectedComponentIn (part v) γ, H.toSystemModel.execInitVal α.1 p = v :=
        h v γ hγ
      obtain ⟨hbcS, hinitS⟩ := hcompB_spec _ v hexS
      have hbγ : b γ = compB (connectedComponentIn (part v) γ) v := hb_eq v γ hγ
      refine ⟨hbγ ▸ hbcS, fun α hα ↦ ?_⟩
      have hαv : α ∈ part v := connectedComponentIn_subset (part v) γ hα
      have hcomp_eq : connectedComponentIn (part v) α = connectedComponentIn (part v) γ :=
        (connectedComponentIn_eq hα).symm
      have hbα : b α = b γ := by rw [hb_eq v α hαv, hbγ, hcomp_eq]
      exact ⟨hbα, hbγ ▸ hinitS α hα⟩
    · have hexS : ∃ p : P, H.IsBroadcastableBy (connectedComponentIn (part v) γ) p ∧
          ∀ α ∈ connectedComponentIn (part v) γ, H.toSystemModel.execInitVal α.1 p = v :=
        h v γ hγ
      have hinitS := (hcompB_spec _ v hexS).2
      have hbγ_init : H.toSystemModel.execInitVal γ.1 (b γ) = v := by
        rw [hb_eq v γ hγ]
        exact hinitS γ (mem_connectedComponentIn hγ)
      exact Set.mem_iUnion.mpr ⟨b γ, Set.mem_iUnion.mpr ⟨γ, Set.mem_iUnion.mpr
        ⟨⟨hγ, rfl, hbγ_init⟩, mem_connectedComponentIn hγ⟩⟩⟩
    · simp only [Set.mem_iUnion] at hγ
      obtain ⟨_, α, ⟨hα, _⟩, hmem⟩ := hγ
      exact connectedComponentIn_subset (part v) α hmem

/-- If `Δ` solves strong stabilizing consensus, its decision sets satisfy
`HasStrongValidityPartition`. -/
theorem HasStrongValidityPartition.of_solvesStrongStabilizing (H : HOSystem P C V)
    {Δ : P → C → V} (h : H.toSystemModel.SolvesStrongStabilizing Δ) :
    H.HasStrongValidityPartition
      (fun v ↦ (H.toSystemModel.stabGlobalDecision Δ h.solvesStabilizing) ⁻¹' {v}) := by
  intro v γ hγ
  obtain ⟨q, hq⟩ := h.exists_initVal_eq_stabGlobalDecision γ
  exact ⟨q, hq.trans hγ⟩

end StrongDecisionSets

end HOSystem

section WeakToStrong

private lemma list_findSome?_eq_some_of_mem {α β : Type*} (f : α → Option β)
    {l : List α} {a : α} {b : β} (ha : a ∈ l) (hfa : (f a).isSome)
    (huniq : ∀ x ∈ l, ∀ y, f x = some y → y = b) :
    l.findSome? f = some b := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
      rw [List.findSome?_cons]
      cases hx : f x with
      | some y => exact congrArg some (huniq x (by simp) y hx)
      | none =>
          rcases List.mem_cons.mp ha with rfl | hmem
          · simp [hx] at hfa
          · exact ih hmem fun z hz y hy ↦ huniq z (List.mem_cons_of_mem x hz) y hy

private noncomputable def viewInitOf? {P V : Type*} [Fintype P]
    (q p : P) (w : SyncLocalView P V) : Option V := by
  classical
  exact (subViewsAtDepth (viewDepth p w) p w).findSome? fun
    | (r, .init v) => if r = q then some v else none
    | (_, .step _) => none

private theorem viewInitOf?_syncLocalView_of_mem_syncHeard {P V : Type*} [Fintype P]
    (I : P → V) (G : CommPattern P) {t : ℕ} {q p : P} (hq : q ∈ syncHeard G t p) :
    viewInitOf? q p (syncLocalView I G t p) = some (I q) := by
  classical
  unfold viewInitOf?
  rw [viewDepth_syncLocalView]
  let fn : P × SyncLocalView P V → Option V := fun
    | (r, .init v) => if r = q then some v else none
    | (_, .step _) => none
  have hmem : (q, .init (I q)) ∈ subViewsAtDepth t p (syncLocalView I G t p) := by
    have hiff := mem_subViewsAtDepth_syncLocalView_iff I G 0 t p q (.init (I q))
    simp only [Nat.zero_add] at hiff
    exact hiff.mpr
      ⟨(mem_syncHeard_iff_causalReachSteps G t q p).mp hq, (syncLocalView_zero I G q).symm⟩
  refine list_findSome?_eq_some_of_mem fn hmem (by simp [fn]) fun x hx y hy ↦ ?_
  rcases x with ⟨r, u⟩
  have hx' := mem_subViewsAtDepth_syncLocalView_iff I G 0 t p r u
  simp only [Nat.zero_add] at hx'
  rcases hx'.mp hx with ⟨_, rfl⟩
  simp only [syncLocalView_zero, fn] at hy
  split_ifs at hy with hrq
  · subst hrq; exact (Option.some.inj hy).symm

private noncomputable def commPatternOfView {P V : Type*} [Fintype P]
    (p : P) (w : SyncLocalView P V) : CommPattern P := by
  classical
  exact fun r s q ↦
    if _hr : r + 1 ≤ viewDepth p w then
      ∃ f : P → Option (SyncLocalView P V),
        (q, SyncLocalView.step f) ∈ subViewsAtDepth (viewDepth p w - (r + 1)) p w ∧
        (f s).isSome
    else False

private theorem syncLocalView_commPatternOfView_aux {P V : Type*} [Fintype P]
    (I J : P → V) (G : CommPattern P) (t : ℕ) (p : P) :
    ∀ r ≤ t, ∀ q : P, causalReachSteps G r (t - r) q p →
      syncLocalView J (commPatternOfView p (syncLocalView I G t p)) r q =
        syncLocalView J G r q := by
  classical
  intro r
  induction r with
  | zero => intro _ q _; simp
  | succ r ih =>
      intro hr1 q hreach
      let G' := commPatternOfView p (syncLocalView I G t p)
      rw [syncLocalView_succ, syncLocalView_succ, SyncLocalView.step.injEq]
      funext s
      have hsub_iff : ∀ f,
          (q, SyncLocalView.step f) ∈
            subViewsAtDepth (t - (r + 1)) p (syncLocalView I G t p) ↔
          causalReachSteps G (r + 1) (t - (r + 1)) q p ∧
            SyncLocalView.step f = syncLocalView I G (r + 1) q := fun f ↦ by
        have hsum : (r + 1) + (t - (r + 1)) = t := Nat.add_sub_cancel' hr1
        have hiff :=
          mem_subViewsAtDepth_syncLocalView_iff I G (r + 1) (t - (r + 1)) p q (.step f)
        rwa [hsum] at hiff
      have hedge : (s = q ∨ G' r s q) ↔ (s = q ∨ G r s q) := by
        constructor
        · rintro (rfl | hG')
          · exact Or.inl rfl
          · simp only [G', commPatternOfView, viewDepth_syncLocalView, hr1, ↓reduceDIte] at hG'
            obtain ⟨f, hfmem, hfsome⟩ := hG'
            have hfeq := (hsub_iff f).mp hfmem |>.2
            rw [syncLocalView_succ, SyncLocalView.step.injEq] at hfeq
            have hfs := congrFun hfeq s
            by_cases hs : s = q ∨ G r s q
            · exact hs
            · simp [hs] at hfs
              simp [hfs] at hfsome
        · intro hs
          rcases hs with rfl | hG
          · exact Or.inl rfl
          · refine Or.inr ?_
            simp only [G', commPatternOfView, viewDepth_syncLocalView, hr1, ↓reduceDIte]
            let f₀ : P → Option (SyncLocalView P V) := fun x ↦
              if x = q ∨ G r x q then some (syncLocalView I G r x) else none
            have hstep : SyncLocalView.step f₀ = syncLocalView I G (r + 1) q := by
              rw [syncLocalView_succ, SyncLocalView.step.injEq]
            refine ⟨f₀, (hsub_iff f₀).mpr ⟨hreach, hstep⟩, ?_⟩
            simp [f₀, hG]
      by_cases hs : s = q ∨ G r s q
      · have hs' : s = q ∨ G' r s q := hedge.mpr hs
        change (if s = q ∨ G' r s q then some _ else none) =
          (if s = q ∨ G r s q then some _ else none)
        simp only [hs, hs', ↓reduceIte, Option.some.injEq]
        have hstep1 : causalReachSteps G r 1 s q :=
          (causalReachSteps_succ G r 0 s q).mpr ⟨s, (causalReachSteps_zero G r s s).mpr rfl, hs⟩
        have hsub_reach : causalReachSteps G r (t - r) s p := by
          rw [show t - r = 1 + (t - (r + 1)) by omega]
          exact causalReachSteps_trans G hstep1 hreach
        exact ih (Nat.le_of_succ_le hr1) s hsub_reach
      · have hs' : ¬ (s = q ∨ G' r s q) := fun h ↦ hs (hedge.mp h)
        change (if s = q ∨ G' r s q then some _ else none) =
          (if s = q ∨ G r s q then some _ else none)
        simp only [hs, hs', ↓reduceIte]

private theorem syncLocalView_commPatternOfView {P V : Type*} [Fintype P]
    (I J : P → V) (G : CommPattern P) (t : ℕ) (p : P) :
    syncLocalView J (commPatternOfView p (syncLocalView I G t p)) t p =
      syncLocalView J G t p :=
  syncLocalView_commPatternOfView_aux I J G t p t le_rfl p
    (by simp)

/-- Two-process synchronous message adversary where process `false` always broadcasts to all
processes from round `0`: non-vacuously instantiates `IsIIASystem`, `SolvesStrongStabilizing`,
`IsProperStabilizing`, and `IsStrongDecisionSets`. -/
def broadcastFalseMA : Set (CommPattern Bool) :=
  {fun _ q p ↦ p = q ∨ q = false}

/-- Leader-listening stabilizing consensus algorithm for `broadcastFalseMA`. -/
noncomputable def broadcastFalseAlg {V : Type*} (p : Bool) (C : SyncConfig Bool V) : V :=
  (viewInitOf? false p (C.localView p)).getD (C.init p)

/-- Joint non-vacuous instantiation of `IsIIASystem`, `SolvesStrongStabilizing`,
`IsProperStabilizing`, and `IsStrongDecisionSets` (`def:strong`, `eq:Sigmavp`) for arbitrary `V`
(including `|V| ≥ 3`). -/
theorem broadcastFalse_joint_strongDecisionSets (V : Type*) :
    let H := maHOSystem Bool V broadcastFalseMA
    H.IsIIASystem ∧
      ∃ hΔ : H.toSystemModel.SolvesStrongStabilizing broadcastFalseAlg,
        H.IsProperStabilizing broadcastFalseAlg hΔ.solvesStabilizing ∧
        H.IsStrongDecisionSets (fun v ↦
          (H.toSystemModel.stabGlobalDecision broadcastFalseAlg hΔ.solvesStabilizing) ⁻¹' {v}) := by
  classical
  let H := maHOSystem Bool V broadcastFalseMA
  let _inst : TopologicalSpace H.toSystemModel.admissible := H.toSystemModel.nonunifTopology
  have hMA : broadcastFalseMA.Nonempty := ⟨_, rfl⟩
  have hIIA : H.IsIIASystem := maIsIIASystem Bool V hMA
  have hAlg : H.toSystemModel.IsStabilizingAlg broadcastFalseAlg := by
    rw [H.toSystemModel.isStabilizingAlg_iff]
    intro p C₁ C₂ h
    have hind : C₁.localView p = C₂.localView p := by
      simpa [H, maHOSystem_toSystemModel] using h
    have hinit : C₁.init p = C₂.init p := SyncConfig.init_eq_of_localView_eq hind
    simp [broadcastFalseAlg, hind, hinit]
  have hheard : ∀ {G : CommPattern Bool}, G ∈ broadcastFalseMA →
      ∀ (t : ℕ) (p : Bool), 1 ≤ t → false ∈ syncHeard G t p := by
    intro G hG t p ht
    have hGeq : G = fun _ q p ↦ p = q ∨ q = false := hG
    refine syncHeard_mono G ht p ?_
    exact (mem_syncHeard_succ_iff G 0 p false).mpr ⟨false, Or.inr (by simp [hGeq]), by simp⟩
  have hstrong : H.toSystemModel.SolvesStrongStabilizing broadcastFalseAlg := by
    refine ⟨hAlg, fun γ hγ ↦ ?_⟩
    rw [maHOSystem_toSystemModel, maSystemModel_admissible_iff] at hγ
    obtain ⟨I, G, hG, rfl⟩ := hγ
    refine ⟨I false, ⟨false, by simp [H]⟩, fun p _ ↦ ⟨1, fun t ht ↦ ?_⟩⟩
    simp [broadcastFalseAlg, viewInitOf?_syncLocalView_of_mem_syncHeard I G (hheard hG t p ht)]
  have hdec : ∀ (γ : H.toSystemModel.admissible) (v : V),
      H.toSystemModel.stabGlobalDecision broadcastFalseAlg hstrong.solvesStabilizing γ = v ↔
        H.toSystemModel.execInitVal γ.1 false = v := by
    intro γ v
    have hγm : γ.1 ∈ (maSystemModel Bool V broadcastFalseMA).admissible := by
      simpa [H, maHOSystem_toSystemModel] using γ.2
    obtain ⟨I, G, hG, hγeq⟩ := (maSystemModel_admissible_iff).mp hγm
    have hspec :=
      H.toSystemModel.stabGlobalDecision_spec broadcastFalseAlg hstrong.solvesStabilizing γ
        (Classical.arbitrary Bool) (by simp [H, maHOSystem_toSystemModel])
    obtain ⟨T, hT⟩ := hspec
    have hval := hT (max 1 T) (le_max_right 1 T)
    have hrun : broadcastFalseAlg (Classical.arbitrary Bool) (γ.1 (max 1 T)) = I false := by
      rw [hγeq]
      simp [broadcastFalseAlg, viewInitOf?_syncLocalView_of_mem_syncHeard I G
        (hheard hG (max 1 T) (Classical.arbitrary Bool) (le_max_left 1 T))]
    have hdec_eq :
        H.toSystemModel.stabGlobalDecision broadcastFalseAlg hstrong.solvesStabilizing γ =
          I false := hval.symm.trans hrun
    have hinit_eq : H.toSystemModel.execInitVal γ.1 false = I false := by
      simp [H, maHOSystem_toSystemModel, hγeq]
    rw [hdec_eq, hinit_eq]
  let part : V → Set H.toSystemModel.admissible := fun v ↦
    (H.toSystemModel.stabGlobalDecision broadcastFalseAlg hstrong.solvesStabilizing) ⁻¹' {v}
  have hpart_open : ∀ v : V, @IsOpen H.toSystemModel.admissible
      H.toSystemModel.nonunifTopology (part v) := by
    intro v
    rw [SystemModel.nonunifTopology_def, Metric.isOpen_weakMetricTopology_iff]
    intro γ hγ
    refine ⟨(2 : ℝ) ^ (-(1 : ℤ)), zpow_pos (by norm_num) _, fun δ hδ ↦ ?_⟩
    rw [QuasiUniformity.mem_forwardOpenBall] at hδ
    obtain ⟨p, _, hpdist⟩ := (H.toSystemModel.nonunifDist_lt_iff (by norm_num)).mp hδ
    obtain ⟨hind, _, _⟩ :=
      (H.toSystemModel.viewDist_lt_inv_two_pow_iff p γ.1 δ.1 1).mp hpdist 1 le_rfl
    have hγm : γ.1 ∈ (maSystemModel Bool V broadcastFalseMA).admissible := by
      simpa [H, maHOSystem_toSystemModel] using γ.2
    have hδm : δ.1 ∈ (maSystemModel Bool V broadcastFalseMA).admissible := by
      simpa [H, maHOSystem_toSystemModel] using δ.2
    obtain ⟨I₁, G₁, hG₁, hγeq⟩ := (maSystemModel_admissible_iff).mp hγm
    obtain ⟨I₂, G₂, _, hδeq⟩ := (maSystemModel_admissible_iff).mp hδm
    have hind' : syncLocalView I₁ G₁ 1 p = syncLocalView I₂ G₂ 1 p := by
      simpa [H, maHOSystem_toSystemModel, hγeq, hδeq] using hind
    have hf_eq : I₁ false = I₂ false :=
      mem_syncHeard_imp_init_eq (hheard hG₁ 1 p le_rfl) hind'
    have hγf : I₁ false = v := by
      have := (hdec γ v).mp hγ
      simpa [H, maHOSystem_toSystemModel, hγeq] using this
    refine (hdec δ v).mpr ?_
    simpa [H, maHOSystem_toSystemModel, hδeq] using hf_eq.symm.trans hγf
  have hprop : H.IsProperStabilizing broadcastFalseAlg hstrong.solvesStabilizing :=
    (H.isProperStabilizing_iff _ _).mpr
      ⟨hIIA, (H.toSystemModel.isProperStabilizing_iff_forall_isSemiOpen _ _).mpr
        fun v ↦ @IsOpen.isSemiOpen _ H.toSystemModel.nonunifTopology _ (hpart_open v)⟩
  have hdisj : Pairwise (Disjoint on part) := fun u w huw ↦
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ huw (h₁.symm.trans h₂)
  have hstrong_sets : H.IsStrongDecisionSets part := by
    refine (H.isStrongDecisionSets_iff_forall_component hdisj).mpr fun v γ hγ ↦ ⟨false, ?_, ?_⟩
    · intro α _ q _
      have hαm : α.1 ∈ (maSystemModel Bool V broadcastFalseMA).admissible := by
        simpa [H, maHOSystem_toSystemModel] using α.2
      obtain ⟨I, G, hG, hαeq⟩ := (maSystemModel_admissible_iff).mp hαm
      refine (HOSystem.mem_hoExec_iff H).mpr ⟨1, ?_⟩
      simp only [H, maHOSystem_ho, hαeq, localView_syncExec, viewHeard_syncLocalView]
      exact hheard hG 1 q le_rfl
    · intro α hα
      exact (hdec α v).mp (connectedComponentIn_subset (part v) γ hα)
  exact ⟨hIIA, hstrong, hprop, hstrong_sets⟩

private noncomputable def simOutput {P V : Type*} [Fintype P]
    (Δ : P → SyncConfig P V → V) (J : P → V) (p : P) (w : SyncLocalView P V) : V :=
  Δ p ⟨viewDepth p w, J, commPatternOfView p w⟩

private noncomputable def strongOfWeakAlg {P V : Type*} [Fintype P]
    (Δ : P → SyncConfig P V → V) (v₀ v₁ : V) (enum : Fin (Fintype.card P) ≃ P)
    (p : P) (C : SyncConfig P V) : V := by
  classical
  let Jstep : Fin (Fintype.card P + 1) → P → V := fun k q ↦
    if (enum.symm q).val < k.val then v₁ else v₀
  let w := C.localView p
  let kOpt : Option (Fin (Fintype.card P)) :=
    (List.finRange (Fintype.card P)).find? fun k ↦
      simOutput Δ (Jstep k.castSucc) p w ≠ simOutput Δ (Jstep k.succ) p w
  exact match kOpt with
  | some k => (viewInitOf? (enum k) p w).getD (C.init p)
  | none => C.init p

private lemma simOutput_syncExec {P V : Type*} [Fintype P] [Nonempty P]
    {MA : Set (CommPattern P)} {Δ : P → SyncConfig P V → V}
    (halg : (maSystemModel P V MA).IsStabilizingAlg Δ) (I J : P → V)
    (G : CommPattern P) (t : ℕ) (p : P) :
    simOutput Δ J p ((syncExec I G t).localView p) = Δ p (syncExec J G t) := by
  unfold simOutput
  refine halg.eq_of_indist (p := p) ?_
  rw [maSystemModel_indist_iff, localView_syncExec, localView_syncExec, SyncConfig.localView_def,
    viewDepth_syncLocalView]
  exact syncLocalView_commPatternOfView I J G t p

/-- Multi-valued Weak ↔ Strong equivalence (`cor:weakisstrong`, dropping `"Proper"`) for any
synchronous message adversary `maHOSystem P V MA`, arbitrary `[Finite P] [Nonempty P]`, and
arbitrary `V : Type*` (including `|V| ≥ 3`). -/
theorem maHOSystem_exists_solvesStabilizing_iff_exists_solvesStrongStabilizing
    {P V : Type*} [Finite P] [Nonempty P] (MA : Set (CommPattern P)) :
    (∃ Δ : P → SyncConfig P V → V, (maSystemModel P V MA).SolvesStabilizing Δ) ↔
      (∃ Δ : P → SyncConfig P V → V, (maSystemModel P V MA).SolvesStrongStabilizing Δ) := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  refine ⟨?_, fun ⟨Δ, hΔ⟩ ↦ ⟨Δ, hΔ.solvesStabilizing⟩⟩
  rintro ⟨Δ, hΔ⟩
  by_cases hsub : Subsingleton V
  · refine ⟨Δ, hΔ.isAlg, fun γ hγ ↦ ?_⟩
    let p₀ := Classical.arbitrary P
    let v := (maSystemModel P V MA).stabGlobalDecision Δ hΔ ⟨γ, hγ⟩
    exact ⟨v, ⟨p₀, Subsingleton.elim _ _⟩, fun p hp ↦
      (maSystemModel P V MA).stabGlobalDecision_spec Δ hΔ ⟨γ, hγ⟩ p hp⟩
  · rw [not_subsingleton_iff_nontrivial] at hsub
    obtain ⟨v₀, v₁, hne⟩ := exists_pair_ne V
    let n := Fintype.card P
    let enum : Fin n ≃ P := (Fintype.equivFin P).symm
    let Δ' := strongOfWeakAlg Δ v₀ v₁ enum
    have hAlg' : (maSystemModel P V MA).IsStabilizingAlg Δ' := by
      rw [(maSystemModel P V MA).isStabilizingAlg_iff]
      intro p C₁ C₂ h
      have hind : C₁.localView p = C₂.localView p := maSystemModel_indist_iff.mp h
      have hinit : C₁.init p = C₂.init p := SyncConfig.init_eq_of_localView_eq hind
      simp [Δ', strongOfWeakAlg, hind, hinit]
    refine ⟨Δ', hAlg', fun γ hγ ↦ ?_⟩
    obtain ⟨I, G, hG, rfl⟩ := (maSystemModel_admissible_iff).mp hγ
    let Jstep : Fin (n + 1) → P → V := fun k q ↦
      if (enum.symm q).val < k.val then v₁ else v₀
    have hJadm : ∀ j : Fin (n + 1), syncExec (Jstep j) G ∈ (maSystemModel P V MA).admissible :=
      fun j ↦ (maSystemModel_admissible_iff).mpr ⟨Jstep j, G, hG, rfl⟩
    let d : Fin (n + 1) → V := fun j ↦
      (maSystemModel P V MA).stabGlobalDecision Δ hΔ ⟨syncExec (Jstep j) G, hJadm j⟩
    have hd0 : d 0 = v₀ := (maSystemModel P V MA).stabGlobalDecision_eq_of_isValent hΔ
      (((maSystemModel P V MA).isValent_iff).mpr ⟨hJadm 0, fun q ↦ by simp [Jstep]⟩)
    have hdn : d ⟨n, Nat.lt_succ_self n⟩ = v₁ :=
      (maSystemModel P V MA).stabGlobalDecision_eq_of_isValent hΔ
        (((maSystemModel P V MA).isValent_iff).mpr ⟨hJadm ⟨n, Nat.lt_succ_self n⟩, fun q ↦ by
          simp [Jstep]⟩)
    have hexk : ∃ k : Fin n, d k.castSucc ≠ d k.succ := by
      by_contra hall
      push Not at hall
      have hconst : ∀ m : ℕ, (hm : m < n + 1) → d ⟨m, hm⟩ = d 0 := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ m ih =>
            intro hm
            have hm' : m < n := Nat.lt_of_succ_lt_succ hm
            exact (hall ⟨m, hm'⟩).symm.trans (ih (Nat.lt_trans hm' (Nat.lt_succ_self n)))
      exact hne (hd0.symm.trans ((hconst n (Nat.lt_succ_self n)).symm.trans hdn))
    choose Tp hTp using fun jp : Fin (n + 1) × P ↦
      (maSystemModel P V MA).stabGlobalDecision_spec Δ hΔ ⟨syncExec (Jstep jp.1) G, hJadm jp.1⟩
        jp.2 (by simp)
    let T₀ := (Finset.univ : Finset (Fin (n + 1) × P)).sup Tp
    have hsim_eq : ∀ t ≥ T₀, ∀ (j : Fin (n + 1)) (p : P),
        simOutput Δ (Jstep j) p ((syncExec I G t).localView p) = d j := by
      intro t ht j p
      rw [simOutput_syncExec hΔ.isAlg I (Jstep j) G t p]
      exact hTp (j, p) t (le_trans (Finset.le_sup (Finset.mem_univ (j, p))) ht)
    let predD : Fin n → Bool := fun k ↦ decide (d k.castSucc ≠ d k.succ)
    have hfind_ne : (List.finRange n).find? (fun k ↦ predD k) ≠ none := by
      intro hnone
      obtain ⟨k, hk⟩ := hexk
      have hfalse := List.find?_eq_none.mp hnone k (List.mem_finRange k)
      exact hfalse (decide_eq_true hk)
    obtain ⟨k₀, hk₀⟩ := Option.ne_none_iff_exists'.mp hfind_ne
    have hk₀_pred : predD k₀ = true := List.find?_some hk₀
    have hk₀_ne : d k₀.castSucc ≠ d k₀.succ := of_decide_eq_true hk₀_pred
    let qstar := enum k₀
    have hheard_all : ∀ p : P, ∃ t : ℕ, qstar ∈ syncHeard G t p := by
      intro p
      by_contra hnev
      push Not at hnev
      have hind_all : ∀ t : ℕ, (maSystemModel P V MA).indist p
          (syncExec (Jstep k₀.castSucc) G t) (syncExec (Jstep k₀.succ) G t) := by
        intro t
        rw [maSystemModel_indist_iff, localView_syncExec, localView_syncExec]
        refine syncLocalView_eq_of_eq_on_syncHeard fun q hq ↦ ?_
        have hne_q : q ≠ qstar := fun heq ↦ hnev t (heq ▸ hq)
        have hne_symm : (enum.symm q).val ≠ k₀.val := fun hval ↦
          hne_q (by dsimp [qstar]; rw [← Fin.ext hval, enum.apply_symm_apply])
        simp only [Jstep, Fin.val_castSucc, Fin.val_succ]
        have hlt_iff : (enum.symm q).val < k₀.val ↔ (enum.symm q).val < k₀.val + 1 := by omega
        simp [hlt_iff]
      have hdec_eq := (maSystemModel P V MA).stabGlobalDecision_eq_of_forall_indist hΔ
        (γ := ⟨syncExec (Jstep k₀.castSucc) G, hJadm k₀.castSucc⟩)
        (δ := ⟨syncExec (Jstep k₀.succ) G, hJadm k₀.succ⟩)
        (by simp) (by simp) hind_all
      exact hk₀_ne hdec_eq
    choose Th hTh using hheard_all
    let T₁ := (Finset.univ : Finset P).sup Th
    refine ⟨I qstar, ⟨qstar, by simp⟩, fun p _ ↦ ⟨max T₀ T₁, fun t ht ↦ ?_⟩⟩
    have ht0 : T₀ ≤ t := le_trans (le_max_left T₀ T₁) ht
    have ht1 : T₁ ≤ t := le_trans (le_max_right T₀ T₁) ht
    have hkOpt_eq : ((List.finRange n).find? fun k : Fin n ↦
        decide (simOutput Δ (Jstep k.castSucc) p ((syncExec I G t).localView p) ≠
          simOutput Δ (Jstep k.succ) p ((syncExec I G t).localView p))) = some k₀ := by
      have hfun : (fun k : Fin n ↦
          decide (simOutput Δ (Jstep k.castSucc) p ((syncExec I G t).localView p) ≠
            simOutput Δ (Jstep k.succ) p ((syncExec I G t).localView p))) = predD := by
        funext k
        rw [hsim_eq t ht0 k.castSucc p, hsim_eq t ht0 k.succ p]
      rw [hfun]
      exact hk₀
    have hq_mem : qstar ∈ syncHeard G t p :=
      syncHeard_mono G (le_trans (Finset.le_sup (Finset.mem_univ p)) ht1) p (hTh p)
    have hinit_view :
        viewInitOf? qstar p ((syncExec I G t).localView p) = some (I qstar) := by
      rw [localView_syncExec]
      exact viewInitOf?_syncLocalView_of_mem_syncHeard I G hq_mem
    dsimp only [Δ', strongOfWeakAlg]
    rw [hkOpt_eq]
    dsimp only
    rw [show enum k₀ = qstar from rfl, hinit_view]
    rfl

namespace SystemModel

/-- Binary equivalence of weak and strong stabilizing consensus (`cor:weakisstrong` for `|V| ≤ 2`,
valid for any `SystemModel`). -/
theorem solvesStrongStabilizing_of_solvesStabilizing_of_card_le_two
    {P C V : Type*} (M : SystemModel P C V) [Nonempty P] [Fintype V] (hV : Fintype.card V ≤ 2)
    {Δ : P → C → V} (hΔ : M.SolvesStabilizing Δ) :
    M.SolvesStrongStabilizing Δ := by
  refine ⟨hΔ.isAlg, fun γ hγ ↦ ?_⟩
  let g : M.admissible := ⟨γ, hγ⟩
  let v := M.stabGlobalDecision Δ hΔ g
  have hspec : ∀ p ∈ M.obExec γ, ∃ T, ∀ t ≥ T, Δ p (γ t) = v :=
    M.stabGlobalDecision_spec Δ hΔ g
  by_cases hex : ∃ q : P, M.execInitVal γ q = v
  · exact ⟨v, hex, hspec⟩
  · exfalso
    push Not at hex
    let q₀ : P := Classical.arbitrary P
    let w := M.execInitVal γ q₀
    have hwv : w ≠ v := hex q₀
    have hall : ∀ q : P, M.execInitVal γ q = w := by
      intro q
      by_contra hqw
      let u := M.execInitVal γ q
      have huv : u ≠ v := hex q
      have huw : u ≠ w := hqw
      classical
      have hcard3 : ({v, w, u} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · exact Finset.notMem_singleton.mpr huw.symm
        · simp [hwv.symm, huv.symm]
      have hle : 3 ≤ Fintype.card V := by
        rw [← hcard3]
        exact Finset.card_le_univ _
      omega
    have hval : M.IsValent w γ := (M.isValent_iff).mpr ⟨hγ, hall⟩
    have hv_eq : v = w := M.stabGlobalDecision_eq_of_isValent hΔ hval
    exact hwv hv_eq.symm

/-- Binary equivalence of weak and strong stabilizing consensus (`cor:weakisstrong` for `|V| ≤ 2`,
valid for any `SystemModel`). -/
theorem solvesStabilizing_iff_solvesStrongStabilizing_of_card_le_two
    {P C V : Type*} (M : SystemModel P C V) [Nonempty P] [Fintype V] (hV : Fintype.card V ≤ 2)
    (Δ : P → C → V) :
    M.SolvesStabilizing Δ ↔ M.SolvesStrongStabilizing Δ :=
  ⟨M.solvesStrongStabilizing_of_solvesStabilizing_of_card_le_two hV,
    SolvesStrongStabilizing.solvesStabilizing⟩

end SystemModel

/-- Explicit `Fin 3` (`|V| = 3`) counterexample showing that without `IsIIASystem`, a genuine
`SystemModel` can solve proper (even `nonunifTopology`-open) weak stabilizing consensus while
admitting no strong stabilizing consensus algorithm (`cor:weakisstrong`). -/
theorem exists_systemModel_solvesStabilizing_proper_not_solvesStrongStabilizing_fin3 :
    ∃ M : SystemModel Bool (SyncConfig Bool (Fin 3)) (Fin 3),
      (∃ Δ, ∃ hΔ : M.SolvesStabilizing Δ, M.IsProperStabilizing Δ hΔ) ∧
      ¬ ∃ Δ, M.SolvesStrongStabilizing Δ := by
  let bothPat : CommPattern Bool := fun _ _ _ ↦ True
  let silentPat : CommPattern Bool := fun _ q p ↦ q = p
  let M : SystemModel Bool (SyncConfig Bool (Fin 3)) (Fin 3) :=
    { indist := fun p C₁ C₂ ↦ C₁.localView p = C₂.localView p
      indist_equiv := fun _ ↦ ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
      ob := fun _ ↦ Set.univ
      admissible := {γ | (∃ v : Fin 3, γ = syncExec (fun _ ↦ v) bothPat) ∨
        ∃ I : Bool → Fin 3, I false ≠ I true ∧ γ = syncExec I silentPat}
      ob_anti := fun _ _ _ _ _ ↦ Subset.rfl
      obExec_nonempty := fun _ _ ↦ ⟨false, by simp⟩
      weakClock := fun p C ↦ viewDepth p (C.localView p)
      weakClock_le := by
        rintro γ _ p C' t h
        have hround : C'.round = t := by
          have := SyncConfig.round_eq_of_localView_eq h
          rcases ‹γ ∈ _› with ⟨v, rfl⟩ | ⟨I, _, rfl⟩ <;> simpa using this
        simpa [SyncConfig.localView_def] using hround.le
      tendsto_weakClock := by
        rintro γ hγ p _
        refine (Filter.tendsto_id : Filter.Tendsto id atTop atTop).congr fun t ↦ ?_
        rcases hγ with ⟨v, rfl⟩ | ⟨I, _, rfl⟩ <;> simp [SyncConfig.localView_def]
      fullInfoRecall := by
        rintro γ hγ δ hδ p t s h r hr
        rcases hγ with ⟨v₁, rfl⟩ | ⟨I₁, _, rfl⟩ <;> rcases hδ with ⟨v₂, rfl⟩ | ⟨I₂, _, rfl⟩ <;>
          (simp only [localView_syncExec] at h ⊢;
           have hts : t = s := by simpa using congrArg (viewDepth p) h;
           cases hts;
           exact syncLocalView_eq_of_le h (by simpa [SyncConfig.localView_def] using hr))
      historyRecall := by
        rintro γ hγ δ hδ p t₁ t₂ s ht₁₂ h
        rcases hγ with ⟨v₁, rfl⟩ | ⟨I₁, _, rfl⟩ <;> rcases hδ with ⟨v₂, rfl⟩ | ⟨I₂, _, rfl⟩ <;>
          (simp only [localView_syncExec] at h ⊢;
           have hts : t₂ = s := by simpa using congrArg (viewDepth p) h;
           cases hts;
           exact ⟨t₁, ht₁₂, syncLocalView_eq_of_le h ht₁₂⟩)
      initVal := fun C p ↦ C.init p
      initVal_eq_of_indist := fun _ _ _ h ↦ SyncConfig.init_eq_of_localView_eq h }
  let Δ : Bool → SyncConfig Bool (Fin 3) → Fin 3 := fun p C ↦
    match C.localView p with
    | .init v => v
    | .step f => if (f (!p)).isSome then C.init p else 2
  have hAlg : M.IsStabilizingAlg Δ := by
    rw [M.isStabilizingAlg_iff]
    intro p C₁ C₂ h
    have hind : C₁.localView p = C₂.localView p := h
    have hinit : C₁.init p = C₂.init p := SyncConfig.init_eq_of_localView_eq hind
    simp [Δ, hind, hinit]
  have hrun_both : ∀ v p t, 1 ≤ t → Δ p (syncExec (fun _ ↦ v) bothPat t) = v := by
    intro v p t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
    simp [Δ, bothPat]
  have hrun_silent : ∀ I p t, 1 ≤ t → Δ p (syncExec I silentPat t) = 2 := by
    intro I p t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
    simp [Δ, silentPat]
  have hΔ : M.SolvesStabilizing Δ := by
    refine ⟨hAlg, ?_, ?_⟩
    · rintro γ (⟨v, rfl⟩ | ⟨I, _, rfl⟩)
      · exact ⟨v, fun p _ ↦ ⟨1, fun t ht ↦ hrun_both v p t ht⟩⟩
      · exact ⟨2, fun p _ ↦ ⟨1, fun t ht ↦ hrun_silent I p t ht⟩⟩
    · intro γ v hval p _
      obtain ⟨hγ, hvals⟩ := (M.isValent_iff).mp hval
      rcases hγ with ⟨w, rfl⟩ | ⟨I, hne, rfl⟩
      · have hwv : w = v := by simpa [SystemModel.execInitVal_apply, M] using hvals p
        subst hwv
        exact ⟨1, fun s hs ↦ hrun_both w p s hs⟩
      · exfalso
        have h0 : I false = v := by simpa [SystemModel.execInitVal_apply, M] using hvals false
        have h1 : I true = v := by simpa [SystemModel.execInitVal_apply, M] using hvals true
        exact hne (h0.trans h1.symm)
  have hdec_both : ∀ v (γ : M.admissible), γ.1 = syncExec (fun _ ↦ v) bothPat →
      M.stabGlobalDecision Δ hΔ γ = v := fun v γ hγ ↦ by
    have hspec := M.stabGlobalDecision_spec Δ hΔ γ false (by simp [M])
    obtain ⟨T, hT⟩ := hspec
    exact (hT (max 1 T) (le_max_right 1 T)).symm.trans (hγ ▸ hrun_both v false _ (le_max_left 1 T))
  have hdec_silent : ∀ I (γ : M.admissible), γ.1 = syncExec I silentPat →
      M.stabGlobalDecision Δ hΔ γ = 2 := fun I γ hγ ↦ by
    have hspec := M.stabGlobalDecision_spec Δ hΔ γ false (by simp [M])
    obtain ⟨T, hT⟩ := hspec
    exact (hT (max 1 T) (le_max_right 1 T)).symm.trans
      (hγ ▸ hrun_silent I false _ (le_max_left 1 T))
  have hboth_dist : ∀ (v : Fin 3) (y : M.admissible),
      M.nonunifDist (syncExec (fun _ ↦ v) bothPat) y.1 < (2 : ℝ) ^ (-(1 : ℤ)) →
        y.1 = syncExec (fun _ ↦ v) bothPat := by
    intro v y hy
    obtain ⟨p, _, hpdist⟩ := (M.nonunifDist_lt_iff (by norm_num)).mp hy
    obtain ⟨hind, _, _⟩ := (M.viewDist_lt_inv_two_pow_iff p _ y.1 1).mp hpdist 1 le_rfl
    simp only [M, localView_syncExec] at hind
    rcases y.2 with ⟨w, hw⟩ | ⟨I, _, hI⟩
    · rw [hw, localView_syncExec] at hind
      rw [hw]
      have hv : v = w := by simpa using congrArg (selfInit p) hind
      rw [hv]
    · rw [hI, localView_syncExec, syncLocalView_succ, syncLocalView_succ] at hind
      have hfn := congrFun (SyncLocalView.step.inj hind) (!p)
      simp [bothPat, silentPat] at hfn
  have hopen : ∀ v : Fin 3, @IsOpen M.admissible M.nonunifTopology
      ((M.stabGlobalDecision Δ hΔ) ⁻¹' {v}) := by
    intro v
    rw [SystemModel.nonunifTopology_def, Metric.isOpen_weakMetricTopology_iff]
    intro γ hγ
    refine ⟨(2 : ℝ) ^ (-(1 : ℤ)), zpow_pos (by norm_num) _, fun δ hδ ↦ ?_⟩
    rw [QuasiUniformity.mem_forwardOpenBall] at hδ
    rcases γ.2 with ⟨w, hw⟩ | ⟨I, hneI, hI⟩
    · have hwv : w = v := by simpa [hdec_both w γ hw] using hγ
      have hδeq : δ.1 = syncExec (fun _ ↦ w) bothPat := hboth_dist w δ (hw ▸ hδ)
      exact (hdec_both w δ hδeq).trans hwv
    · have hv2 : 2 = v := by simpa [hdec_silent I γ hI] using hγ
      subst hv2
      rcases δ.2 with ⟨w, hw⟩ | ⟨J, _, hJ⟩
      · have hsymm : M.nonunifDist (syncExec (fun _ ↦ w) bothPat) (syncExec I silentPat) <
            (2 : ℝ) ^ (-(1 : ℤ)) := by
          simpa [M.nonunifDist_symm, hI, hw] using hδ
        have hfalse := hboth_dist w ⟨syncExec I silentPat, Or.inr ⟨I, hneI, rfl⟩⟩ hsymm
        have hdiff := congrArg (fun C ↦ C.history 0 (!false) false) (congrFun hfalse 1)
        simp [bothPat, silentPat] at hdiff
      · exact hdec_silent J δ hJ
  have hprop : M.IsProperStabilizing Δ hΔ :=
    (M.isProperStabilizing_iff_forall_isSemiOpen Δ hΔ).mpr
      fun v ↦ @IsOpen.isSemiOpen _ M.nonunifTopology _ (hopen v)
  refine ⟨M, ⟨Δ, hΔ, hprop⟩, ?_⟩
  rintro ⟨Δ', hΔ'⟩
  let run : Fin 3 → Fin 3 → ℕ → SyncConfig Bool (Fin 3) := fun a b ↦
    syncExec (fun p ↦ if !p then a else b) silentPat
  have hrun_adm : ∀ a b : Fin 3, a ≠ b → run a b ∈ M.admissible := fun a b hab ↦
    Or.inr ⟨fun p ↦ if !p then a else b, by simpa using hab, rfl⟩
  have hrun_ind : ∀ (p : Bool) (a₁ b₁ a₂ b₂ : Fin 3),
      (if !p then a₁ else b₁) = (if !p then a₂ else b₂) →
      ∀ t : ℕ, M.indist p (run a₁ b₁ t) (run a₂ b₂ t) := fun p a₁ b₁ a₂ b₂ heq t ↦ by
    have hsing : syncHeard silentPat t p = {p} := by
      induction t with
      | zero => simp
      | succ t ih => ext x; rw [mem_syncHeard_succ_iff]; simp [silentPat, ih, eq_comm]
    simp only [M, run, localView_syncExec]
    refine syncLocalView_eq_of_eq_on_syncHeard fun q hq ↦ ?_
    rw [hsing, Set.mem_singleton_iff] at hq
    subst hq; exact heq
  have hstab_ne : ∀ {a b v : Fin 3} (hab : a ≠ b),
      M.stabGlobalDecision Δ' hΔ'.solvesStabilizing ⟨run a b, hrun_adm a b hab⟩ = v →
      v = a ∨ v = b := by
    intro a b v hab hv
    obtain ⟨q, hq⟩ := hΔ'.exists_initVal_eq_stabGlobalDecision ⟨run a b, hrun_adm a b hab⟩
    subst hv
    cases q with
    | false => exact Or.inl (by simpa [run, M, SystemModel.execInitVal_apply] using hq.symm)
    | true => exact Or.inr (by simpa [run, M, SystemModel.execInitVal_apply] using hq.symm)
  rcases hstab_ne (a := 0) (b := 1) (by decide) rfl with h0 | h1
  · have h02 : M.stabGlobalDecision Δ' hΔ'.solvesStabilizing ⟨run 0 2, hrun_adm 0 2 (by decide)⟩ =
        0 := by
      have := M.stabGlobalDecision_eq_of_forall_indist hΔ'.solvesStabilizing
        (γ := ⟨run 0 1, hrun_adm 0 1 (by decide)⟩) (δ := ⟨run 0 2, hrun_adm 0 2 (by decide)⟩)
        (by simp [M]) (by simp [M]) (hrun_ind false 0 1 0 2 rfl)
      exact this.symm.trans h0
    have h12 : M.stabGlobalDecision Δ' hΔ'.solvesStabilizing ⟨run 1 2, hrun_adm 1 2 (by decide)⟩ =
        0 := by
      have := M.stabGlobalDecision_eq_of_forall_indist hΔ'.solvesStabilizing
        (γ := ⟨run 0 2, hrun_adm 0 2 (by decide)⟩) (δ := ⟨run 1 2, hrun_adm 1 2 (by decide)⟩)
        (by simp [M]) (by simp [M]) (hrun_ind true 0 2 1 2 rfl)
      exact this.symm.trans h02
    rcases hstab_ne (a := 1) (b := 2) (by decide) h12 with h | h <;> exact absurd h (by decide)
  · have h21 : M.stabGlobalDecision Δ' hΔ'.solvesStabilizing ⟨run 2 1, hrun_adm 2 1 (by decide)⟩ =
        1 := by
      have := M.stabGlobalDecision_eq_of_forall_indist hΔ'.solvesStabilizing
        (γ := ⟨run 0 1, hrun_adm 0 1 (by decide)⟩) (δ := ⟨run 2 1, hrun_adm 2 1 (by decide)⟩)
        (by simp [M]) (by simp [M]) (hrun_ind true 0 1 2 1 rfl)
      exact this.symm.trans h1
    have h20 : M.stabGlobalDecision Δ' hΔ'.solvesStabilizing ⟨run 2 0, hrun_adm 2 0 (by decide)⟩ =
        1 := by
      have := M.stabGlobalDecision_eq_of_forall_indist hΔ'.solvesStabilizing
        (γ := ⟨run 2 1, hrun_adm 2 1 (by decide)⟩) (δ := ⟨run 2 0, hrun_adm 2 0 (by decide)⟩)
        (by simp [M]) (by simp [M]) (hrun_ind false 2 1 2 0 rfl)
      exact this.symm.trans h21
    rcases hstab_ne (a := 2) (b := 0) (by decide) h20 with h | h <;> exact absurd h (by decide)

end WeakToStrong

section EmptyKernelImpossibility

/-- Empty-kernel impossibility theorem (`§7.2.2`, `[Thm. 6]{CM19:DC}`): if an IIA `HOSystem` over
a finite process set `P` and nontrivial value set `V` admits an execution `γ` with empty
broadcaster set `H.broadcasters γ = ∅`, then stabilizing consensus is unsolvable. -/
theorem HOSystem.not_solvesStabilizing_of_exists_broadcasters_empty {P C V : Type*}
    (H : HOSystem P C V) [Finite P] [Nontrivial V] (hIIA : H.IsIIASystem)
    (hbc : ∃ γ ∈ H.admissible, H.broadcasters γ = ∅) :
    ¬ ∃ Δ : P → C → V, H.toSystemModel.SolvesStabilizing Δ := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  rintro ⟨Δ, hΔ⟩
  obtain ⟨v₀, v₁, hne⟩ := exists_pair_ne V
  obtain ⟨γ₀, hγ₀, hbc0⟩ := hbc
  let I₀ := H.toSystemModel.execInitVal γ₀
  have hγ₀_mem : γ₀ ∈ H.admissibleWith I₀ :=
    (HOSystem.mem_admissibleWith_iff H).mpr ⟨hγ₀, rfl⟩
  let L : List P := (Finset.univ : Finset P).toList
  let Iseq : ℕ → P → V := fun k p ↦ if p ∈ L.take k then v₁ else v₀
  obtain ⟨e₀, he₀⟩ := hIIA.exists_equiv I₀ (Iseq 0)
  have he₀_adm : (e₀ ⟨γ₀, hγ₀_mem⟩).1 ∈ H.admissible :=
    ((HOSystem.mem_admissibleWith_iff H).mp (e₀ ⟨γ₀, hγ₀_mem⟩).2).1
  have hex : ∀ k : ℕ, ∃ α : H.admissibleWith (Iseq k),
      H.broadcasters α.1 = ∅ ∧
      H.toSystemModel.stabGlobalDecision Δ hΔ
        ⟨α.1, ((HOSystem.mem_admissibleWith_iff H).mp α.2).1⟩ =
      H.toSystemModel.stabGlobalDecision Δ hΔ ⟨(e₀ ⟨γ₀, hγ₀_mem⟩).1, he₀_adm⟩ := by
    intro k
    induction k with
    | zero =>
        refine ⟨e₀ ⟨γ₀, hγ₀_mem⟩, ?_, rfl⟩
        simpa [he₀.broadcasters_eq ⟨γ₀, hγ₀_mem⟩] using hbc0
    | succ k ih =>
        obtain ⟨α, hαbc, hαdec⟩ := ih
        have hαadm : α.1 ∈ H.admissible := ((HOSystem.mem_admissibleWith_iff H).mp α.2).1
        obtain ⟨ek, hek⟩ := hIIA.exists_equiv (Iseq k) (Iseq (k + 1))
        let β : H.admissibleWith (Iseq (k + 1)) := ek α
        have hβadm : β.1 ∈ H.admissible := ((HOSystem.mem_admissibleWith_iff H).mp β.2).1
        have hβbc : H.broadcasters β.1 = ∅ := by
          simpa [β, hek.broadcasters_eq α] using hαbc
        by_cases hk : k < L.length
        · let pk : P := L[k]
          have hpk_not_bc : pk ∉ H.broadcasters α.1 := by rw [hαbc]; exact notMem_empty pk
          rw [HOSystem.mem_broadcasters_iff] at hpk_not_bc
          push Not at hpk_not_bc
          obtain ⟨q, hqob, hqnot⟩ := hpk_not_bc
          have hqobβ : q ∈ H.toSystemModel.obExec β.1 := by
            simpa [β, hek.obExec_eq α] using hqob
          have hind : ∀ t : ℕ, H.indist q (α.1 t) (β.1 t) := by
            intro t
            refine hek.indist_self_of_eq_on_ho α q t fun x hx ↦ ?_
            have hxn : x ≠ pk := fun hEq ↦
              hqnot ((HOSystem.mem_hoExec_iff H).mpr ⟨t, hEq ▸ hx⟩)
            simp only [Iseq]
            have heqv : x ∈ L.take (k + 1) ↔ x ∈ L.take k := by
              rw [List.take_add_one, List.getElem?_eq_getElem hk]
              simp only [Option.toList_some, List.mem_append, List.mem_singleton]
              exact ⟨fun h ↦ h.elim id (fun he ↦ False.elim (hxn he)), Or.inl⟩
            simp only [heqv]
          have hdec_eq := H.toSystemModel.stabGlobalDecision_eq_of_forall_indist hΔ
            (γ := ⟨α.1, hαadm⟩) (δ := ⟨β.1, hβadm⟩) hqob hqobβ hind
          exact ⟨β, hβbc, hdec_eq.symm.trans hαdec⟩
        · have hIeq : Iseq (k + 1) = Iseq k := by
            funext p
            have htake : L.take (k + 1) = L.take k := by
              rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
            simp [Iseq, htake]
          let q := Classical.choose (H.toSystemModel.nonempty_obExec hαadm)
          have hqob : q ∈ H.toSystemModel.obExec α.1 :=
            Classical.choose_spec (H.toSystemModel.nonempty_obExec hαadm)
          have hqobβ : q ∈ H.toSystemModel.obExec β.1 := by
            simpa [β, hek.obExec_eq α] using hqob
          have hind : ∀ t : ℕ, H.indist q (α.1 t) (β.1 t) := fun t ↦
            hek.indist_self_of_eq_on_ho α q t fun x _ ↦ (congrFun hIeq x).symm
          have hdec_eq := H.toSystemModel.stabGlobalDecision_eq_of_forall_indist hΔ
            (γ := ⟨α.1, hαadm⟩) (δ := ⟨β.1, hβadm⟩) hqob hqobβ hind
          exact ⟨β, hβbc, hdec_eq.symm.trans hαdec⟩
  obtain ⟨α₀, _, hα₀dec⟩ := hex 0
  obtain ⟨αn, _, hαndec⟩ := hex L.length
  have hI₀ : Iseq 0 = fun _ ↦ v₀ := by funext p; simp [Iseq]
  have hIn : Iseq L.length = fun _ ↦ v₁ := by
    funext p
    have hmem : p ∈ L := Finset.mem_toList.mpr (Finset.mem_univ p)
    simp [Iseq, List.take_length, hmem]
  have hval₀ : H.toSystemModel.IsValent v₀ α₀.1 :=
    (HOSystem.isValent_iff_mem_admissibleWith_const H).mpr (hI₀ ▸ α₀.2)
  have hval₁ : H.toSystemModel.IsValent v₁ αn.1 :=
    (HOSystem.isValent_iff_mem_admissibleWith_const H).mpr (hIn ▸ αn.2)
  have hv₀ : H.toSystemModel.stabGlobalDecision Δ hΔ
      ⟨α₀.1, ((HOSystem.mem_admissibleWith_iff H).mp α₀.2).1⟩ = v₀ :=
    H.toSystemModel.stabGlobalDecision_eq_of_isValent hΔ hval₀
  have hv₁ : H.toSystemModel.stabGlobalDecision Δ hΔ
      ⟨αn.1, ((HOSystem.mem_admissibleWith_iff H).mp αn.2).1⟩ = v₁ :=
    H.toSystemModel.stabGlobalDecision_eq_of_isValent hΔ hval₁
  exact hne (hv₀.symm.trans (hα₀dec.trans hαndec.symm) |>.trans hv₁)

/-- Prefixing `t₀` silent (no-message) rounds before round `t₀` of a pattern `G`. -/
def silentPrefix {P : Type*} (t₀ : ℕ) (G : CommPattern P) : CommPattern P :=
  fun r q p ↦ t₀ ≤ r ∧ G r q p

/-- Empty-kernel property of a synchronous communication pattern `G` (`§7.2.2`,
`[Thm. 6]{CM19:DC}`): there exists a round `t₀` from which onward no process can causally reach
all other processes. -/
def IsEmptyKernel {P : Type*} (G : CommPattern P) : Prop :=
  ∃ t₀ : ℕ, ∀ p : P, ∃ q : P, ∀ k : ℕ, ¬ causalReachSteps G t₀ k p q

theorem isEmptyKernel_def {P : Type*} (G : CommPattern P) :
    IsEmptyKernel G = ∃ t₀ : ℕ, ∀ p : P, ∃ q : P, ∀ k : ℕ, ¬ causalReachSteps G t₀ k p q := by
  rfl

private theorem syncHeard_silentPrefix_le {P : Type*} (t₀ : ℕ) (G : CommPattern P)
    {t : ℕ} (ht : t ≤ t₀) (q : P) :
    syncHeard (silentPrefix t₀ G) t q = {q} := by
  induction t with
  | zero => simp
  | succ t ih =>
      ext x
      simp only [mem_syncHeard_succ_iff, mem_singleton_iff]
      constructor
      · rintro ⟨s, hsq, hxs⟩
        rcases hsq with rfl | hgt
        · simpa [ih (Nat.le_of_succ_le ht)] using hxs
        · exact False.elim (by simp [silentPrefix] at hgt; omega)
      · intro hx
        rw [hx]
        exact ⟨q, Or.inl rfl, by rw [ih (Nat.le_of_succ_le ht)]; exact Set.mem_singleton q⟩

theorem mem_syncHeard_silentPrefix_add_iff {P : Type*} (t₀ k : ℕ) (G : CommPattern P)
    (p q : P) :
    p ∈ syncHeard (silentPrefix t₀ G) (t₀ + k) q ↔ causalReachSteps G t₀ k p q := by
  induction k generalizing q with
  | zero => simp [syncHeard_silentPrefix_le t₀ G le_rfl q]
  | succ k ih =>
      rw [← Nat.add_assoc]
      simp only [mem_syncHeard_succ_iff, causalReachSteps_succ]
      constructor
      · rintro ⟨s, hsq, hps⟩
        have hsq' : s = q ∨ G (t₀ + k) s q := hsq.imp id (fun h ↦ h.2)
        exact ⟨s, (ih s).mp hps, hsq'⟩
      · rintro ⟨s, hps, hsq⟩
        have hsq' : s = q ∨ silentPrefix t₀ G (t₀ + k) s q :=
          hsq.imp id (fun h ↦ ⟨Nat.le_add_right t₀ k, h⟩)
        exact ⟨s, hsq', (ih s).mpr hps⟩

/-- Any pattern with an empty kernel at `t₀` induces an empty broadcaster set once processes start
at round `t₀` (`silentPrefix t₀ G`). -/
theorem broadcasters_silentPrefix_eq_empty_of_isEmptyKernel {P V : Type*} [Nonempty P]
    (MA : Set (CommPattern P)) (I : P → V) {G : CommPattern P} {t₀ : ℕ}
    (hk : ∀ p : P, ∃ q : P, ∀ k : ℕ, ¬ causalReachSteps G t₀ k p q) :
    (maHOSystem P V MA).broadcasters (syncExec I (silentPrefix t₀ G)) = ∅ := by
  ext p
  simp only [maHOSystem_broadcasters_iff, mem_empty_iff_false, iff_false, not_forall]
  obtain ⟨q, hq⟩ := hk p
  refine ⟨q, fun ⟨t, ht⟩ ↦ ?_⟩
  rcases le_or_gt t t₀ with htt₀ | ht₀t
  · have hqp : p = q := by
      have ht' := syncHeard_silentPrefix_le t₀ G htt₀ q ▸ ht
      exact Set.mem_singleton_iff.mp ht'
    exact hq 0 (by simpa using hqp)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht₀t.le
    exact hq k ((mem_syncHeard_silentPrefix_add_iff t₀ k G p q).mp ht)

/-- Empty-kernel impossibility for synchronous message adversaries (`§7.2.2`, `[Thm. 6]{CM19:DC}`):
if `MA` admits a silent-prefix pattern `silentPrefix t₀ G` of an empty-kernel witness, stabilizing
consensus is unsolvable in `maSystemModel P V MA`. -/
theorem maHOSystem_not_solvesStabilizing_of_emptyKernel {P V : Type*} [Finite P] [Nonempty P]
    [Nontrivial V] {MA : Set (CommPattern P)} (hMA : MA.Nonempty) {G : CommPattern P}
    {t₀ : ℕ} (hmem : silentPrefix t₀ G ∈ MA)
    (hk : ∀ p : P, ∃ q : P, ∀ k : ℕ, ¬ causalReachSteps G t₀ k p q) :
    ¬ ∃ Δ : P → SyncConfig P V → V, (maSystemModel P V MA).SolvesStabilizing Δ := by
  let H := maHOSystem P V MA
  let _ : Nonempty (P → V) := ⟨fun _ ↦ Classical.arbitrary V⟩
  let I : P → V := Classical.arbitrary (P → V)
  have hmem' : syncExec I (silentPrefix t₀ G) ∈ H.admissible := by
    dsimp only [H]
    rw [show (maHOSystem P V MA).admissible = (maSystemModel P V MA).admissible from
      congrArg SystemModel.admissible (maHOSystem_toSystemModel P V MA)]
    exact (maSystemModel_admissible_iff).mpr ⟨I, silentPrefix t₀ G, hmem, rfl⟩
  have hnot := H.not_solvesStabilizing_of_exists_broadcasters_empty (maIsIIASystem P V hMA)
    ⟨syncExec I (silentPrefix t₀ G), hmem',
      broadcasters_silentPrefix_eq_empty_of_isEmptyKernel MA I hk⟩
  simpa [H, maHOSystem_toSystemModel] using hnot

end EmptyKernelImpossibility

end Papers.arxiv_2411_07106
