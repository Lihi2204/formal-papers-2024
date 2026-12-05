module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melih İs, İsmet Karaca, "$m-$homotopic
   Distances in Digital Images", arXiv:2408.15596, https://arxiv.org/abs/2408.15596. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2408.15596/README.md.
-/

public import PaperLib.Topology.Digital.Basic
public import PaperLib.Topology.Digital.Homotopy
public import PaperLib.Topology.Digital.HomotopicDistance
public import PaperLib.Topology.Digital.DigitalCircle
public import Papers.arxiv_2408_15596.Defs

/-!
# Digital $m$-Homotopic Distance, $m$-Category, and $m$-Topological Complexity

Formalization of Section 3 (`\label{sec:2}`) of Melih İs and İsmet Karaca,
*"$m$-homotopic Distances in Digital Images"* (`arXiv:2408.15596`), together with Section 2
(`\label{sec:1}`) correspondence notes and hypothesis-sharpness counterexamples and repaired
theorems:

1. **Binary digital $m$-homotopic distance (`\label{subsec:1}`)**: symmetry, zero-distance
   characterizations (`DigitalMHomotopic` in general vs. full `DigitalHomotopic` on domains
   isomorphic to finite $m$-dimensional Kong complexes, contrasted with $C_8$ at $m = 1$),
   $\mathrm{D}_m \le \mathrm{D}$, finiteness on finite domains into preconnected targets (contrasted
   with disconnected targets), homotopy invariance, and left/right composition inequalities.
2. **Digital $m$-category, $m$-topological complexity, and fibrations (`\label{subsec:2}`)**:
   comparisons $\mathrm{cat}_m \le \mathrm{cat}$ and $\mathrm{TC}^m \le \mathrm{TC}$, constant-map
   characterizations of $\mathrm{cat}_m(A, \kappa)$ and $\mathrm{cat}_m(h; \kappa, \mu)$ into
   preconnected targets, $\mathrm{TC}^m(A, \kappa) = \mathrm{D}_m(\mathrm{pr}_1, \mathrm{pr}_2)$,
   the sandwich chain $\mathrm{D}_m(h, k) \le \mathrm{cat}_m(A, \kappa) \le \mathrm{TC}^m(A, \kappa)
   \le \mathrm{cat}_m(A \times A, \kappa \boxtimes \kappa)$, $\mathrm{cat}_m(\Delta) =
   \mathrm{cat}_m(A, \kappa)$, repaired map-$m$-category bounds for $\mathrm{D}_m(h, k)$
   (contrasted with $C_8$ at $m = 2$), and the fibration formula $\mathrm{TC}^m(h; \kappa, \mu) =
   \mathrm{D}_m(h \circ \mathrm{pr}_1, \mathrm{pr}_2)$ on $E \times B$ contrasted with
   `digitalDomMapMTC` along $\mathbb{Z} \to C_8$.

## Main declarations

- **Section 3.1 (`\label{subsec:1}`)**: `digitalMDist_comm`,
  `digitalMDist_eq_zero_iff`, `digitalMDist_eq_zero_of_digitalHomotopic`,
  `digitalMDist_eq_zero_iff_digitalHomotopic_of_iso_complex`,
  `digitalMDist_one_id_const_digitalCircleEight_counterexample`,
  `digitalMDist_le_digitalDist`, `digitalMDist_lt_top_of_finite`,
  `digitalMDist_eq_top_of_not_reachable`,
  `exists_finite_connected_domain_digitalMDist_eq_top`,
  `digitalMDist_congr_of_digitalMHomotopic`, `digitalMDist_congr`,
  `digitalMDist_comp_left_le`, `digitalMDist_comp_right_le`.
- **Section 3.2 (`\label{subsec:2}`)**: `digitalMapMCat_le_digitalMapCat`,
  `digitalMCat_le_digitalCat`, `digitalMapMCat_le_digitalMDist_const`,
  `digitalMapMCat_eq_digitalMDist_const`,
  `digitalMCat_eq_digitalMDist_id_const`, `digitalMDist_le_digitalMCat`,
  `not_digitalMDist_le_digitalMCat_of_disconnected_codomain`,
  `digitalMapMTC_le_digitalMapTC`, `digitalMTC_le_digitalTC`,
  `digitalDomMapMTC_le_digitalDomMapTC`,
  `not_hasLiteralUnivMTCSectionOn_diagonal_digitalCircleEight`,
  `digitalMDist_fst_snd_le_digitalMapMTC`,
  `digitalMapMTC_eq_digitalMDist_of_isDigitalFibration`,
  `digitalMTC_eq_digitalMDist_fst_snd`, `digitalMCat_le_digitalMTC`,
  `not_digitalMCat_le_digitalMTC_of_isEmpty`, `digitalMDist_le_digitalMTC`,
  `digitalMTC_le_digitalMCat_prod`,
  `digitalMDist_le_digitalMCat_le_digitalMTC_le_prod`,
  `exists_disconnected_digitalMapMCat_ne_digitalMDist_const`,
  `not_digitalMDist_le_digitalMapMCat_digitalCircleEight`,
  `digitalMDist_le_digitalMapMCat_of_digitalMNullhomotopic`,
  `digitalMDist_add_one_le_mul_digitalMapMCat`,
  `digitalMapMCat_eq_zero_iff`,
  `digitalMapMCat_eq_zero_of_digitalNullhomotopic`,
  `digitalMapMCat_eq_zero_of_domain_digitalContractible`,
  `digitalMapMCat_eq_zero_of_codomain_digitalContractible`,
  `digitalMapMCat_diag`, `digitalMDist_le_digitalMapMTC_of_isDigitalFibration`,
  `digitalDomMapMTC_le_digitalMapMTC_of_isDigitalFibration`,
  `digitalDomMapMTC_eq_digitalMapMTC_of_section`,
  `digitalDomMapMTC_ne_digitalMapMTC_digitalCircleEightCover`,
  `not_digitalMDist_le_digitalDomMapMTC_digitalCircleEightCover`.

## Source correspondence

`main.tex` (`arXiv:2408.15596`):
- `\label{sec:1}` (Section 2): `kongAdj`, `DigitalDominates`,
  `digitalContinuous_of_digitalDominates_right`, `digitalContinuous_of_digitalDominates_left`,
  `npProd`, `strongPi`, `kongAdjStrongProdIso`, `kongAdjInduceStrongProdIso`,
  `not_kongAdj_two_one_strongProd_eq`, `DigitalHomotopic`, `DigitalContractible`,
  `DigitalHomotopyEquiv`, `DigitalFiberHomotopyEquiv`, `IsDigitalFibration`, `digitalFnGraph`,
  `digitalFnCurryIso`, `digitalHigherTC`, `digitalDomHigherMapTC`, `DigitalMHomotopic`.
- `\label{subsec:1}`, `\label{def1}`, `\label{thm3}`, `\label{cor1}`, `\label{prop1}` (Section 3.1):
  `digitalMDist_comm`, `digitalMDist_eq_zero_of_digitalHomotopic`, `digitalMDist_eq_zero_iff`,
  `digitalMDist_eq_zero_iff_digitalHomotopic_of_iso_complex`,
  `digitalMDist_one_id_const_digitalCircleEight_counterexample`, `digitalMDist_le_digitalDist`,
  `digitalMDist_lt_top_of_finite`, `exists_finite_connected_domain_digitalMDist_eq_top`,
  `digitalMDist_congr_of_digitalMHomotopic`, `digitalMDist_congr`, `digitalMDist_comp_left_le`,
  `digitalMDist_comp_right_le`.
- `\label{subsec:2}`, `\label{def2}`, `\label{thm1}`, `\label{cor2}`, `\label{def3}`,
  `\label{thm2}`, `\label{cor3}`, `\label{def5}`, `\label{def6}`, `\label{thm4}`, `\label{cor4}`
  (Section 3.2): `digitalMCat_le_digitalCat`, `digitalMapMCat_le_digitalMapCat`,
  `digitalMCat_eq_digitalMDist_id_const`, `digitalMDist_le_digitalMCat`,
  `not_digitalMDist_le_digitalMCat_of_disconnected_codomain`, `digitalMTC_le_digitalTC`,
  `not_hasLiteralUnivMTCSectionOn_diagonal_digitalCircleEight`,
  `digitalMTC_eq_digitalMDist_fst_snd`,
  `digitalMDist_le_digitalMTC`, `digitalMCat_le_digitalMTC`, `digitalMTC_le_digitalMCat_prod`,
  `digitalMDist_le_digitalMCat_le_digitalMTC_le_prod`, `digitalMapMCat_eq_digitalMDist_const`,
  `exists_disconnected_digitalMapMCat_ne_digitalMDist_const`,
  `not_digitalMDist_le_digitalMapMCat_digitalCircleEight`,
  `digitalMDist_le_digitalMapMCat_of_digitalMNullhomotopic`,
  `digitalMDist_add_one_le_mul_digitalMapMCat`, `digitalMapMCat_eq_zero_iff`,
  `digitalMapMCat_eq_zero_of_digitalNullhomotopic`,
  `digitalMapMCat_eq_zero_of_domain_digitalContractible`,
  `digitalMapMCat_eq_zero_of_codomain_digitalContractible`, `digitalMapMCat_diag`,
  `digitalMapMTC_le_digitalMapTC`, `digitalDomMapMTC_le_digitalDomMapTC`,
  `digitalMapMTC_eq_digitalMDist_of_isDigitalFibration`,
  `digitalMDist_le_digitalMapMTC_of_isDigitalFibration`,
  `digitalDomMapMTC_le_digitalMapMTC_of_isDigitalFibration`,
  `digitalDomMapMTC_eq_digitalMapMTC_of_section`,
  `digitalDomMapMTC_ne_digitalMapMTC_digitalCircleEightCover`,
  `not_digitalMDist_le_digitalDomMapMTC_digitalCircleEightCover`.
-/

@[expose] public section

namespace Papers.arxiv_2408_15596

open SimpleGraph SimpleGraph.Digital PaperLib.SimpleGraph.Digital

/-! ### 0. Private Helpers -/

section PrivateHelpers

private lemma finOne_iUnion_eq_univ {α : Type*} {X : Fin 1 → Set α}
    (hcov : (⋃ j, X j) = Set.univ) : X 0 = Set.univ := by
  ext a
  simp only [Set.mem_univ, iff_true]
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov ▸ Set.mem_univ a)
  rwa [Subsingleton.elim j 0] at hj

private lemma digitalMHomotopic_of_induce_eq_univ {m : ℕ} {A B : Type*} {κ : SimpleGraph A}
    {μ : SimpleGraph B} {S : Set A} (hS : S = Set.univ) {h k : A → B}
    (H : DigitalMHomotopic m (κ.induce S) μ (fun x ↦ h x.1) (fun x ↦ k x.1)) :
    DigitalMHomotopic m κ μ h k :=
  H.comp_right ((digitalContinuous_id κ).subtypeMk fun _ ↦ hS ▸ Set.mem_univ _)

private lemma digitalMNullhomotopic_of_induce_eq_univ {m : ℕ} {A B : Type*} {κ : SimpleGraph A}
    {μ : SimpleGraph B} {S : Set A} (hS : S = Set.univ) {h : A → B}
    (H : DigitalMNullhomotopic m (κ.induce S) μ (fun x ↦ h x.1)) :
    DigitalMNullhomotopic m κ μ h :=
  H.comp_right ((digitalContinuous_id κ).subtypeMk fun _ ↦ hS ▸ Set.mem_univ _)

private def singletonZeroPoint : ↥(({![0]} : Finset (Fin 1 → ℤ)) : Set (Fin 1 → ℤ)) :=
  ⟨![0], Finset.mem_coe.mpr (Finset.mem_singleton_self _)⟩

private lemma eq_singletonZeroPoint
    (u : ↥(({![0]} : Finset (Fin 1 → ℤ)) : Set (Fin 1 → ℤ))) : u = singletonZeroPoint :=
  Subtype.ext (Finset.mem_singleton.mp (Finset.mem_coe.mp u.2))

private lemma connected_singletonZero :
    ((digitalGridGraph 1 1).induce (({![0]} : Finset (Fin 1 → ℤ)) : Set (Fin 1
      → ℤ))).Connected where
  preconnected u v := by rw [eq_singletonZeroPoint u, eq_singletonZeroPoint v]
  nonempty := ⟨singletonZeroPoint⟩

private def twoPointDisconnectedFinset : Finset (Fin 1 → ℤ) := {![0], ![2]}

private def twoPointZero : ↥(twoPointDisconnectedFinset : Set (Fin 1 → ℤ)) :=
  ⟨![0], Finset.mem_coe.mpr (by simp [twoPointDisconnectedFinset])⟩

private def twoPointTwo : ↥(twoPointDisconnectedFinset : Set (Fin 1 → ℤ)) :=
  ⟨![2], Finset.mem_coe.mpr (by simp [twoPointDisconnectedFinset])⟩

private lemma twoPointDisconnected_eq_bot :
    (digitalGridGraph 1 1).induce (twoPointDisconnectedFinset : Set (Fin 1 → ℤ)) = ⊥ := by
  ext u v
  simp only [induce_adj, digitalGridGraph_self_adj, bot_adj, iff_false, not_and, Fin.forall_fin_one]
  intro hne hle
  have hu : u.1 = ![0] ∨ u.1 = ![2] := by
    simpa [twoPointDisconnectedFinset] using Finset.mem_coe.mp u.2
  have hv : v.1 = ![0] ∨ v.1 = ![2] := by
    simpa [twoPointDisconnectedFinset] using Finset.mem_coe.mp v.2
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · exact hne (hu.trans hv.symm)
  · simp [hu, hv] at hle
  · simp [hu, hv] at hle
  · exact hne (hu.trans hv.symm)

private lemma not_reachable_twoPointZero_twoPointTwo :
    ¬ ((digitalGridGraph 1 1).induce (twoPointDisconnectedFinset : Set (Fin 1 → ℤ))).Reachable
        twoPointZero twoPointTwo := by
  rw [twoPointDisconnected_eq_bot, reachable_bot]
  intro heq
  have h0 : (0 : ℤ) = 2 := congrFun (congrArg Subtype.val heq) 0
  omega

private lemma preconnected_intLineGraph : intLineGraph.Preconnected := fun x y ↦ by
  let a := min x y
  let b := max x y
  have hx : x ∈ Set.Icc a b := ⟨min_le_left x y, le_max_left x y⟩
  have hy : y ∈ Set.Icc a b := ⟨min_le_right x y, le_max_right x y⟩
  exact (digitalContinuous_subtypeVal intLineGraph (Set.Icc a b)).reachable
    (preconnected_digitalIntervalGraph a b ⟨x, hx⟩ ⟨y, hy⟩)

private lemma digitalNullhomotopic_intLineGraph_of_finite {X : Type*} [Finite X]
    {δ : SimpleGraph X} {f : X → ℤ} (hf : DigitalContinuous δ intLineGraph f) :
    DigitalNullhomotopic δ intLineGraph f := by
  rcases isEmpty_or_nonempty X with _ | hne
  · exact ⟨0, digitalHomotopic_of_isEmpty⟩
  · cases nonempty_fintype X
    let a : ℤ := Finset.univ.inf' Finset.univ_nonempty f
    let b : ℤ := Finset.univ.sup' Finset.univ_nonempty f
    obtain ⟨x₀⟩ := hne
    have hab : a ≤ b := (Finset.inf'_le f (Finset.mem_univ x₀)).trans
      (Finset.le_sup' f (Finset.mem_univ x₀))
    have hmem (x : X) : f x ∈ Set.Icc a b :=
      ⟨Finset.inf'_le f (Finset.mem_univ x), Finset.le_sup' f (Finset.mem_univ x)⟩
    have hnull := (digitalContractible_digitalIntervalGraph hab).digitalNullhomotopic_of_codomain
      (hf.subtypeMk hmem)
    exact DigitalNullhomotopic.comp_left (h := fun x ↦ ⟨f x, hmem x⟩)
      (digitalContinuous_subtypeVal intLineGraph (Set.Icc a b)) hnull

private lemma digitalMNullhomotopic_intLineGraph {m : ℕ} {A : Type*} {κ : SimpleGraph A}
    {f : A → ℤ} (hf : DigitalContinuous κ intLineGraph f) :
    DigitalMNullhomotopic m κ intLineGraph f :=
  fun _ _ _ _ _ hφ ↦ digitalNullhomotopic_intLineGraph_of_finite (hf.comp hφ)

end PrivateHelpers

/-! ### 1. Digital $m$-Homotopic Distance (Section 3.1) -/

section DigitalMHomotopicDistanceCalculus

/-- Symmetry of binary digital $m$-homotopic distance:
`digitalMDist m κ μ h k = digitalMDist m κ μ k h`. -/
theorem digitalMDist_comm (m : ℕ) {A B : Type*} (κ : SimpleGraph A) (μ : SimpleGraph B)
    (h k : A → B) : digitalMDist m κ μ h k = digitalMDist m κ μ k h := by
  have hle : ∀ {f g : A → B}, digitalMDist m κ μ f g ≤ digitalMDist m κ μ g f :=
    fun {f g} ↦ le_digitalMDist_iff.mpr fun q ⟨X, huniv, hX⟩ ↦
      digitalMDist_le_coe_iff.mpr ⟨X, huniv, fun j ↦ (hX j).symm⟩
  exact le_antisymm hle hle

/-- Binary digital $m$-homotopic distance `digitalMDist m κ μ h k` vanishes iff `h` and `k` are
digitally $(\kappa, \mu)$-$m$-homotopic. -/
theorem digitalMDist_eq_zero_iff (m : ℕ) {A B : Type*} (κ : SimpleGraph A) (μ : SimpleGraph B)
    (h k : A → B) : digitalMDist m κ μ h k = 0 ↔ DigitalMHomotopic m κ μ h k := by
  rw [← nonpos_iff_eq_zero, show (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) from rfl,
    digitalMDist_le_coe_iff, hasDigitalMDistCover_iff]
  refine ⟨fun ⟨X, hcov, hX⟩ ↦
    digitalMHomotopic_of_induce_eq_univ (finOne_iUnion_eq_univ hcov) (hX 0),
    fun H ↦ ⟨fun _ ↦ Set.univ, Set.iUnion_const Set.univ, fun _ ↦ H.restrict Set.univ⟩⟩

/-- Digitally $(\kappa, \mu)$-homotopic maps have digital $m$-homotopic distance `0` for every
`m : ℕ`. -/
theorem digitalMDist_eq_zero_of_digitalHomotopic {A B : Type*} {κ : SimpleGraph A}
    {μ : SimpleGraph B} {h k : A → B} (hhom : DigitalHomotopic κ μ h k) (m : ℕ) :
    digitalMDist m κ μ h k = 0 :=
  (digitalMDist_eq_zero_iff m κ μ h k).mpr (digitalMHomotopic_of_digitalHomotopic hhom)

/-- When `(A, κ)` is graph-isomorphic to a finite $m$-dimensional Kong complex `(P, c_p)` with
`1 ≤ p ≤ m`, `digitalMDist m κ μ h k = 0` is equivalent to full digital homotopy
`DigitalHomotopic κ μ h k`. -/
theorem digitalMDist_eq_zero_iff_digitalHomotopic_of_iso_complex {m p : ℕ} {A B : Type*}
    {κ : SimpleGraph A} (hp1 : 1 ≤ p) (hpm : p ≤ m) {P : Finset (Fin m → ℤ)}
    (e : (digitalGridGraph m p).induce (P : Set (Fin m → ℤ)) ≃g κ) (μ : SimpleGraph B) (h k : A
      → B) :
    digitalMDist m κ μ h k = 0 ↔ DigitalHomotopic κ μ h k := by
  refine ⟨fun hz ↦ ?_, fun hhom ↦ digitalMDist_eq_zero_of_digitalHomotopic hhom m⟩
  have hm := (digitalMDist_eq_zero_iff m κ μ h k).mp hz
  have hprobe :=
    (hm P p hp1 hpm e (Iso.digitalContinuous e)).comp_right (Iso.digitalContinuous_symm e)
  have heq₁ : (h ∘ e) ∘ e.symm = h := funext fun a ↦ congrArg h (e.apply_symm_apply a)
  have heq₂ : (k ∘ e) ∘ e.symm = k := funext fun a ↦ congrArg k (e.apply_symm_apply a)
  rwa [heq₁, heq₂] at hprobe

/-- Counterexample showing that `digitalMDist m κ μ h k = 0` does not imply
`DigitalHomotopic κ μ h k` when the domain dimension exceeds `m`: on the $8$-point Kong digital
circle `digitalCircleEightGraph` in $\mathbb{Z}^2$, `id` and
`Function.const _ digitalCircleEightBase` have $1$-homotopic distance `0` yet are not digitally
homotopic. -/
theorem digitalMDist_one_id_const_digitalCircleEight_counterexample :
    digitalMDist 1 digitalCircleEightGraph digitalCircleEightGraph
        id (Function.const _ digitalCircleEightBase) = 0 ∧
      ¬ DigitalHomotopic digitalCircleEightGraph digitalCircleEightGraph
        id (Function.const _ digitalCircleEightBase) := by
  refine ⟨(digitalMDist_eq_zero_iff 1 _ _ _ _).mpr fun P p hp1 hp φ hφ ↦ ?_,
    not_digitalHomotopic_id_const_digitalCircleEight digitalCircleEightBase⟩
  have hp_eq : p = 1 := le_antisymm hp hp1
  subst hp_eq
  exact (digitalNullhomotopic_of_kongAdj_one_finset connected_digitalCircleEightGraph hφ
    ).digitalHomotopic_of_preconnected connected_digitalCircleEightGraph.preconnected
    (digitalNullhomotopic_const _ _ digitalCircleEightBase)

/-- Digital $m$-homotopic distance never exceeds classical digital homotopic distance:
`digitalMDist m κ μ h k ≤ digitalDist κ μ h k`. -/
theorem digitalMDist_le_digitalDist (m : ℕ) {A B : Type*} (κ : SimpleGraph A) (μ : SimpleGraph B)
    (h k : A → B) : digitalMDist m κ μ h k ≤ digitalDist κ μ h k := by
  rw [digitalDist_def, le_digitalHigherDist_iff]
  intro q hq
  obtain ⟨X, huniv, hX⟩ := digitalDist_le_coe_iff.mp (digitalHigherDist_le_coe_iff.mpr hq)
  exact digitalMDist_le_coe_iff.mpr ⟨X, huniv, fun j ↦ digitalMHomotopic_of_digitalHomotopic (hX j)⟩

/-- On any finite domain `A` into a preconnected target `(B, μ)`, the digital $m$-homotopic distance
`digitalMDist m κ μ h k` is finite (`< ⊤`). -/
theorem digitalMDist_lt_top_of_finite {A B : Type*} [Finite A] (m : ℕ) (κ : SimpleGraph A)
    {μ : SimpleGraph B} (hconn : μ.Preconnected) (h k : A → B) :
    digitalMDist m κ μ h k < ⊤ :=
  lt_of_le_of_lt (digitalMDist_le_digitalDist m κ μ h k) (digitalDist_lt_top_of_finite hconn)

/-- Reachability obstruction for digital $m$-homotopic distance (`1 ≤ m`): if some `a₀ : A` has
images `h a₀` and `k a₀` in distinct connected components of `μ`, then
`digitalMDist m κ μ h k = ⊤`. -/
theorem digitalMDist_eq_top_of_not_reachable {m : ℕ} (hm : 1 ≤ m) {A B : Type*}
    (κ : SimpleGraph A) {μ : SimpleGraph B} {h k : A → B} {a₀ : A}
    (hnr : ¬ μ.Reachable (h a₀) (k a₀)) :
    digitalMDist m κ μ h k = ⊤ := by
  rw [eq_top_iff]
  refine le_digitalMDist_iff.mpr fun q ⟨X, huniv, hX⟩ ↦ False.elim (hnr ?_)
  obtain ⟨j, ha₀⟩ := Set.mem_iUnion.mp (huniv.symm ▸ Set.mem_univ a₀)
  let P : Finset (Fin m → ℤ) := {0}
  have _ : Nonempty ↥(P : Set (Fin m → ℤ)) :=
    ⟨⟨0, Finset.mem_coe.mpr (Finset.mem_singleton_self 0)⟩⟩
  have hhom := hX j P 1 le_rfl hm (fun _ ↦ ⟨a₀, ha₀⟩)
    (digitalContinuous_const _ (κ.induce (X j)) ⟨a₀, ha₀⟩)
  exact hhom.reachable_of_const

/-- Counterexample showing that codomain preconnectedness cannot be omitted from finiteness of
`digitalMDist`: on the finite connected singleton domain `A = {![0]} ⊆ ℤ¹` into the finite
disconnected two-point image `B = {![0], ![2]} ⊆ ℤ¹` under `digitalGridGraph 1 1`, there exist
digitally
continuous maps `h, k : A → B` with `digitalMDist 1 κ μ h k = ⊤`. -/
theorem exists_finite_connected_domain_digitalMDist_eq_top :
    let A : Finset (Fin 1 → ℤ) := {![0]}
    let B : Finset (Fin 1 → ℤ) := {![0], ![2]}
    let κ : SimpleGraph ↥(A : Set (Fin 1 → ℤ)) :=
      (digitalGridGraph 1 1).induce (A : Set (Fin 1 → ℤ))
    let μ : SimpleGraph ↥(B : Set (Fin 1 → ℤ)) :=
      (digitalGridGraph 1 1).induce (B : Set (Fin 1 → ℤ))
    ∃ h k : ↥(A : Set (Fin 1 → ℤ)) → ↥(B : Set (Fin 1 → ℤ)),
      κ.Connected ∧ Finite ↥(A : Set (Fin 1 → ℤ)) ∧ Finite ↥(B : Set (Fin 1 → ℤ)) ∧
        DigitalContinuous κ μ h ∧ DigitalContinuous κ μ k ∧
        digitalMDist 1 κ μ h k = ⊤ := by
  intro A B κ μ
  exact ⟨Function.const _ twoPointZero, Function.const _ twoPointTwo,
    connected_singletonZero, inferInstance, inferInstance,
    digitalContinuous_const κ μ twoPointZero, digitalContinuous_const κ μ twoPointTwo,
    digitalMDist_eq_top_of_not_reachable (a₀ := singletonZeroPoint) le_rfl κ
      not_reachable_twoPointZero_twoPointTwo⟩

/-- Digital $m$-homotopy invariance of `digitalMDist`: replacing both arguments by digitally
$(\kappa, \mu)$-$m$-homotopic maps preserves `digitalMDist m κ μ`. -/
theorem digitalMDist_congr_of_digitalMHomotopic (m : ℕ) {A B : Type*} {κ : SimpleGraph A}
    {μ : SimpleGraph B} {h₁ h₂ k₁ k₂ : A → B} (hh : DigitalMHomotopic m κ μ h₁ h₂)
    (hk : DigitalMHomotopic m κ μ k₁ k₂) :
    digitalMDist m κ μ h₁ k₁ = digitalMDist m κ μ h₂ k₂ := by
  have hle : ∀ {f₁ f₂ g₁ g₂ : A → B}, DigitalMHomotopic m κ μ f₁ f₂ →
      DigitalMHomotopic m κ μ g₁ g₂ → digitalMDist m κ μ f₂ g₂ ≤ digitalMDist m κ μ f₁ g₁ :=
    fun H₁ H₂ ↦ le_digitalMDist_iff.mpr fun q ⟨X, huniv, hX⟩ ↦
      digitalMDist_le_coe_iff.mpr ⟨X, huniv, fun j ↦
        (H₁.symm.restrict (X j)).trans ((hX j).trans (H₂.restrict (X j)))⟩
  exact le_antisymm (hle hh.symm hk.symm) (hle hh hk)

/-- Digital homotopy invariance of `digitalMDist`: if `h₁ ≃ h₂` and `k₁ ≃ k₂`, then
`digitalMDist m κ μ h₁ k₁ = digitalMDist m κ μ h₂ k₂`. -/
theorem digitalMDist_congr (m : ℕ) {A B : Type*} {κ : SimpleGraph A} {μ : SimpleGraph B}
    {h₁ h₂ k₁ k₂ : A → B} (hh : DigitalHomotopic κ μ h₁ h₂) (hk : DigitalHomotopic κ μ k₁ k₂) :
    digitalMDist m κ μ h₁ k₁ = digitalMDist m κ μ h₂ k₂ :=
  digitalMDist_congr_of_digitalMHomotopic m
    (digitalMHomotopic_of_digitalHomotopic hh) (digitalMHomotopic_of_digitalHomotopic hk)

/-- Left composition inequality: post-composing with a digitally $(\mu, \nu)$-continuous map
`α : B → C` cannot increase `digitalMDist`. -/
theorem digitalMDist_comp_left_le (m : ℕ) {A B C : Type*} (κ : SimpleGraph A)
    {μ : SimpleGraph B} {ν : SimpleGraph C} {α : B → C} (hα : DigitalContinuous μ ν α)
    (h k : A → B) : digitalMDist m κ ν (α ∘ h) (α ∘ k) ≤ digitalMDist m κ μ h k :=
  le_digitalMDist_iff.mpr fun _ ⟨X, huniv, hX⟩ ↦
    digitalMDist_le_coe_iff.mpr ⟨X, huniv, fun j ↦ (hX j).comp_left hα⟩

/-- Right composition inequality: pre-composing with a digitally $(\nu, \kappa)$-continuous map
`β : C → A` cannot increase `digitalMDist`. -/
theorem digitalMDist_comp_right_le (m : ℕ) {A B C : Type*} {κ : SimpleGraph A}
    (μ : SimpleGraph B) {ν : SimpleGraph C} (h k : A → B) {β : C → A}
    (hβ : DigitalContinuous ν κ β) :
    digitalMDist m ν μ (h ∘ β) (k ∘ β) ≤ digitalMDist m κ μ h k := by
  refine le_digitalMDist_iff.mpr fun _ ⟨X, huniv, hX⟩ ↦
    digitalMDist_le_coe_iff.mpr ⟨fun j ↦ β ⁻¹' X j, ?_, fun j ↦ ?_⟩
  · rw [← Set.preimage_iUnion, huniv, Set.preimage_univ]
  · exact (hX j).comp_right ((hβ.restrict (β ⁻¹' X j)).subtypeMk fun c ↦ c.2)

end DigitalMHomotopicDistanceCalculus

/-! ### 2. Digital $m$-Category and Digital $m$-Topological Complexity (Section 3.2) -/

section DigitalMCatAndMTC

/-- Digital map $m$-category never exceeds classical digital map category:
`digitalMapMCat m κ μ h ≤ digitalMapCat κ μ h`. -/
theorem digitalMapMCat_le_digitalMapCat (m : ℕ) {A B : Type*} (κ : SimpleGraph A)
    (μ : SimpleGraph B) (h : A → B) :
    digitalMapMCat m κ μ h ≤ digitalMapCat κ μ h := by
  rw [digitalMapCat_def, le_sInf_iff, Set.forall_mem_image]
  rintro _ ⟨X, huniv, hX⟩
  exact digitalMapMCat_le_coe_iff.mpr
    ⟨X, huniv, fun j ↦ digitalMNullhomotopic_of_digitalNullhomotopic (hX j)⟩

/-- Digital $m$-Lusternik–Schnirelmann category never exceeds classical digital LS-category:
`digitalMCat m κ ≤ digitalCat κ`. -/
theorem digitalMCat_le_digitalCat (m : ℕ) {A : Type*} (κ : SimpleGraph A) :
    digitalMCat m κ ≤ digitalCat κ :=
  digitalMapMCat_le_digitalMapCat m κ κ id

/-- Unconditional upper bound `digitalMapMCat m κ μ h ≤ digitalMDist m κ μ h (Function.const A c)`
for any point `c : B`. -/
theorem digitalMapMCat_le_digitalMDist_const (m : ℕ) {A B : Type*} (κ : SimpleGraph A)
    (μ : SimpleGraph B) (h : A → B) (c : B) :
    digitalMapMCat m κ μ h ≤ digitalMDist m κ μ h (Function.const A c) :=
  le_digitalMDist_iff.mpr fun _ ⟨X, huniv, hX⟩ ↦
    digitalMapMCat_le_coe_iff.mpr ⟨X, huniv,
      fun j P p hp1 hpm φ hφ ↦ ⟨c, hX j P p hp1 hpm φ hφ⟩⟩

/-- Into a preconnected target `(B, μ)`, the digital $m$-category `digitalMapMCat m κ μ h` equals
`digitalMDist m κ μ h (Function.const A c)` for any `c : B`. -/
theorem digitalMapMCat_eq_digitalMDist_const (m : ℕ) {A B : Type*} (κ : SimpleGraph A)
    {μ : SimpleGraph B} (hconn : μ.Preconnected) (h : A → B) (c : B) :
    digitalMapMCat m κ μ h = digitalMDist m κ μ h (Function.const A c) := by
  refine le_antisymm (digitalMapMCat_le_digitalMDist_const m κ μ h c) ?_
  refine le_digitalMapMCat_iff.mpr fun _ ⟨X, huniv, hX⟩ ↦
    digitalMDist_le_coe_iff.mpr ⟨X, huniv, fun j ↦ ?_⟩
  exact (digitalMNullhomotopic_iff_digitalMHomotopic_const hconn c).mp (hX j)

/-- On any preconnected digital image `(A, κ)`, `digitalMCat m κ` equals
`digitalMDist m κ κ id (Function.const A c)` for any basepoint `c : A`. -/
theorem digitalMCat_eq_digitalMDist_id_const (m : ℕ) {A : Type*} {κ : SimpleGraph A}
    (hconn : κ.Preconnected) (c : A) :
    digitalMCat m κ = digitalMDist m κ κ id (Function.const A c) :=
  digitalMapMCat_eq_digitalMDist_const m κ hconn id c

/-- For digitally $(\kappa, \mu)$-continuous maps `h, k : A → B` into a preconnected target
`(B, μ)`, `digitalMDist m κ μ h k ≤ digitalMCat m κ`. -/
theorem digitalMDist_le_digitalMCat (m : ℕ) {A B : Type*} (κ : SimpleGraph A)
    {μ : SimpleGraph B} (hconn : μ.Preconnected) {h k : A → B}
    (hh : DigitalContinuous κ μ h) (hk : DigitalContinuous κ μ k) :
    digitalMDist m κ μ h k ≤ digitalMCat m κ := by
  refine le_digitalMCat_iff.mpr fun _ ⟨X, huniv, hX⟩ ↦
    digitalMDist_le_coe_iff.mpr ⟨X, huniv, fun j P p hp1 hpm φ hφ ↦ ?_⟩
  have hnull := hX j P p hp1 hpm φ hφ
  exact (DigitalNullhomotopic.comp_left (h := (fun x ↦ id x.1) ∘ φ) hh
    hnull).digitalHomotopic_of_preconnected hconn
    (DigitalNullhomotopic.comp_left (h := (fun x ↦ id x.1) ∘ φ) hk hnull)

/-- Disconnected-codomain counterexample to `digitalMDist m κ μ h k ≤ digitalMCat m κ`: on
`A = {![0]} ⊆ ℤ¹` and `B = {![0], ![2]} ⊆ ℤ¹` under `digitalGridGraph 1 1`, `digitalMCat 1 κ = 0`
while
`digitalMDist 1 κ μ h k = ⊤`. -/
theorem not_digitalMDist_le_digitalMCat_of_disconnected_codomain :
    let A : Finset (Fin 1 → ℤ) := {![0]}
    let B : Finset (Fin 1 → ℤ) := {![0], ![2]}
    let κ : SimpleGraph ↥(A : Set (Fin 1 → ℤ)) :=
      (digitalGridGraph 1 1).induce (A : Set (Fin 1 → ℤ))
    let μ : SimpleGraph ↥(B : Set (Fin 1 → ℤ)) :=
      (digitalGridGraph 1 1).induce (B : Set (Fin 1 → ℤ))
    ∃ h k : ↥(A : Set (Fin 1 → ℤ)) → ↥(B : Set (Fin 1 → ℤ)),
      κ.Connected ∧ DigitalContinuous κ μ h ∧ DigitalContinuous κ μ k ∧
        digitalMCat 1 κ = 0 ∧ digitalMDist 1 κ μ h k = ⊤ ∧
        ¬ digitalMDist 1 κ μ h k ≤ digitalMCat 1 κ := by
  intro A B κ μ
  have hcat : digitalMCat 1 κ = 0 := by
    rw [digitalMCat_eq_digitalMDist_id_const 1 connected_singletonZero.preconnected
      singletonZeroPoint]
    exact digitalMDist_eq_zero_of_digitalHomotopic
      (DigitalHomotopic.of_eq (digitalContinuous_id κ) (funext eq_singletonZeroPoint)) 1
  have htop : digitalMDist 1 κ μ (Function.const _ twoPointZero)
      (Function.const _ twoPointTwo) = ⊤ :=
    digitalMDist_eq_top_of_not_reachable (a₀ := singletonZeroPoint) le_rfl κ
      not_reachable_twoPointZero_twoPointTwo
  refine ⟨Function.const _ twoPointZero, Function.const _ twoPointTwo, connected_singletonZero,
    digitalContinuous_const κ μ twoPointZero, digitalContinuous_const κ μ twoPointTwo,
    hcat, htop, ?_⟩
  rw [htop, hcat]; simp

/-- Sectional digital map $m$-topological complexity never exceeds Pavešić's sectional digital map
topological complexity: `digitalMapMTC m κ μ h ≤ digitalMapTC κ μ h`. -/
theorem digitalMapMTC_le_digitalMapTC (m : ℕ) {E B : Type*} (κ : SimpleGraph E)
    (μ : SimpleGraph B) (h : E → B) :
    digitalMapMTC m κ μ h ≤ digitalMapTC κ μ h := by
  rw [digitalMapTC_def, le_sInf_iff, Set.forall_mem_image]
  rintro _ ⟨X, huniv, hX⟩
  refine digitalMapMTC_le_coe_iff.mpr ⟨X, huniv, fun j P p _ _ φ hφ ↦ ?_⟩
  obtain ⟨z, s, hs, hsec⟩ := hX j
  exact ⟨z, s ∘ φ, hs.comp hφ, hsec.comp_right hφ⟩

/-- Digital $m$-topological complexity never exceeds Farber's digital topological complexity:
`digitalMTC m κ ≤ digitalTC κ`. -/
theorem digitalMTC_le_digitalTC (m : ℕ) {A : Type*} (κ : SimpleGraph A) :
    digitalMTC m κ ≤ digitalTC κ :=
  digitalMapMTC_le_digitalMapTC m κ κ id

/-- Domain-product map $m$-complexity never exceeds classical domain-product map complexity:
`digitalDomMapMTC m κ μ h ≤ digitalDomMapTC κ μ h`. -/
theorem digitalDomMapMTC_le_digitalDomMapTC (m : ℕ) {E B : Type*} (κ : SimpleGraph E)
    (μ : SimpleGraph B) (h : E → B) :
    digitalDomMapMTC m κ μ h ≤ digitalDomMapTC κ μ h := by
  rw [digitalDomMapMTC_def, digitalDomMapTC_def]
  exact digitalMDist_le_digitalDist m (κ ⊠ κ) μ (h ∘ Prod.fst) (h ∘ Prod.snd)

/-- Counterexample refuting the literal universal-`s_j` local section predicate
`HasLiteralUnivMTCSectionOn`: on the diagonal `U = { p | p.1 = p.2 }` of
`digitalCircleEight × digitalCircleEight` at `m = 2`, the restricted projections `Prod.fst` and
`Prod.snd` are digitally $2$-homotopic, yet `HasLiteralUnivMTCSectionOn 2 _ _ id 0 U` fails. -/
theorem not_hasLiteralUnivMTCSectionOn_diagonal_digitalCircleEight :
    let U : Set (↥(digitalCircleEight : Set (Fin 2 → ℤ)) ×
      ↥(digitalCircleEight : Set (Fin 2 → ℤ))) := { p | p.1 = p.2 }
    DigitalMHomotopic 2
        ((digitalCircleEightGraph ⊠ digitalCircleEightGraph).induce U)
        digitalCircleEightGraph (Prod.fst ∘ Subtype.val) (Prod.snd ∘ Subtype.val) ∧
      ¬ HasLiteralUnivMTCSectionOn 2 digitalCircleEightGraph digitalCircleEightGraph id 0 U := by
  intro U
  refine ⟨digitalMHomotopic_of_digitalHomotopic
    (DigitalHomotopic.of_eq ((digitalContinuous_fst _ _).restrict U)
      (funext fun u ↦ u.2)), fun hLit ↦ ?_⟩
  let φ : ↥(digitalCircleEight : Set (Fin 2 → ℤ)) → U := fun x ↦ ⟨(x, x), rfl⟩
  have hφ : DigitalContinuous ((digitalGridGraph 2 1).induce (digitalCircleEight : Set (Fin 2 → ℤ)))
      ((digitalCircleEightGraph ⊠ digitalCircleEightGraph).induce U) φ := by
    rw [← digitalCircleEightGraph_def]
    exact (digitalContinuous_diag digitalCircleEightGraph).subtypeMk fun _ ↦ rfl
  let s : U → DigitalContinuousMap (digitalIntervalGraph 0 0) digitalCircleEightGraph :=
    Function.const U (digitalConstPathZero digitalCircleEightGraph digitalCircleEightBase)
  have hs : DigitalContinuous ((digitalCircleEightGraph ⊠ digitalCircleEightGraph).induce U)
      (digitalFnGraph (digitalIntervalGraph 0 0) digitalCircleEightGraph) s :=
    digitalContinuous_const _ _ _
  have hhom := (hasLiteralUnivMTCSectionOn_iff.mp hLit
    digitalCircleEight 1 le_rfl (by decide) φ hφ s hs).comp_left
    (digitalContinuous_fst digitalCircleEightGraph digitalCircleEightGraph)
  rw [← digitalCircleEightGraph_def] at hhom
  exact not_digitalHomotopic_id_const_digitalCircleEight digitalCircleEightBase hhom.symm

/-- Lower bound `digitalMDist m (κ ⊠ μ) μ (h ∘ Prod.fst) Prod.snd ≤ digitalMapMTC m κ μ h` for any
digitally $(\kappa, \mu)$-continuous map `h : E → B`. -/
theorem digitalMDist_fst_snd_le_digitalMapMTC {E B : Type*} {κ : SimpleGraph E}
    {μ : SimpleGraph B} {h : E → B} (hh : DigitalContinuous κ μ h) (m : ℕ) :
    digitalMDist m (κ ⊠ μ) μ (h ∘ Prod.fst) Prod.snd ≤ digitalMapMTC m κ μ h := by
  refine le_digitalMapMTC_iff.mpr fun q ⟨X, huniv, hX⟩ ↦
    digitalMDist_le_coe_iff.mpr ⟨X, huniv, fun j P p hp1 hpm φ hφ ↦ ?_⟩
  obtain ⟨z, s, hs, hsec⟩ := hX j P p hp1 hpm φ hφ
  have h1 : DigitalHomotopic ((digitalGridGraph m p).induce (P : Set (Fin m → ℤ))) μ
      (fun x ↦ h (φ x).1.1) (fun x ↦ h ((s x) (digitalIntervalZero z))) :=
    (hsec.comp_left (digitalContinuous_fst κ μ)).symm.comp_left hh
  have h2 : DigitalHomotopic ((digitalGridGraph m p).induce (P : Set (Fin m → ℤ))) μ
      (fun x ↦ h ((s x) (digitalIntervalZero z))) (fun x ↦ h ((s x) (digitalIntervalEnd z))) :=
    (digitalHomotopic_endpoints_of_pathMap hs).comp_left hh
  have h3 : DigitalHomotopic ((digitalGridGraph m p).induce (P : Set (Fin m → ℤ))) μ
      (fun x ↦ h ((s x) (digitalIntervalEnd z))) (fun x ↦ (φ x).1.2) :=
    hsec.comp_left (digitalContinuous_snd κ μ)
  exact h1.trans (h2.trans h3)

/-- For every digital fibration `IsDigitalFibration κ μ h`, the sectional map $m$-topological
complexity `digitalMapMTC m κ μ h` equals `digitalMDist m (κ ⊠ μ) μ (h ∘ Prod.fst) Prod.snd`. -/
theorem digitalMapMTC_eq_digitalMDist_of_isDigitalFibration {E B : Type*} {κ : SimpleGraph E}
    {μ : SimpleGraph B} {h : E → B} (hf : IsDigitalFibration κ μ h) (m : ℕ) :
    digitalMapMTC m κ μ h = digitalMDist m (κ ⊠ μ) μ (h ∘ Prod.fst) Prod.snd := by
  refine le_antisymm ?_ (digitalMDist_fst_snd_le_digitalMapMTC hf.digitalContinuous m)
  refine le_digitalMDist_iff.mpr fun q ⟨X, huniv, hX⟩ ↦
    digitalMapMTC_le_coe_iff.mpr ⟨X, huniv, fun j P p hp1 hpm φ hφ ↦ ?_⟩
  let δP := (digitalGridGraph m p).induce (P : Set (Fin m → ℤ))
  obtain ⟨z, K, hK, h0, hz⟩ := hX j P p hp1 hpm φ hφ
  obtain ⟨K', hK', hproj, hinit⟩ :=
    hf.hasDigitalHLP δP z (fun x ↦ (φ x).1.1) K
      (((digitalContinuous_fst κ μ).restrict (X j)).comp hφ) hK (fun x ↦ (h0 x).symm)
  let K'm : DigitalContinuousMap (δP ⊠ digitalIntervalGraph 0 (z : ℤ)) κ := ⟨K', hK'⟩
  let K'c := DigitalContinuousMap.curry K'm
  refine ⟨z, K'c, K'c.digitalContinuous, ?_⟩
  have heq : (fun x ↦ digitalMapPathEndpoints κ h z (K'c x)) = fun x ↦ (φ x).1 := by
    ext x
    · exact hinit x
    · exact (hproj (x, digitalIntervalEnd z)).trans (hz x)
  exact DigitalHomotopic.of_eq
    ((digitalContinuous_digitalMapPathEndpoints hf.digitalContinuous z).comp
      K'c.digitalContinuous) heq

/-- Farber-type projection characterization of digital $m$-topological complexity:
`digitalMTC m κ = digitalMDist m (κ ⊠ κ) κ Prod.fst Prod.snd`. -/
theorem digitalMTC_eq_digitalMDist_fst_snd (m : ℕ) {A : Type*} (κ : SimpleGraph A) :
    digitalMTC m κ = digitalMDist m (κ ⊠ κ) κ Prod.fst Prod.snd :=
  digitalMapMTC_eq_digitalMDist_of_isDigitalFibration (isDigitalFibration_id κ) m

/-- On any nonempty digital image `(A, κ)`, `digitalMCat m κ ≤ digitalMTC m κ`. -/
theorem digitalMCat_le_digitalMTC {A : Type*} [Nonempty A] (m : ℕ) (κ : SimpleGraph A) :
    digitalMCat m κ ≤ digitalMTC m κ := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  calc digitalMCat m κ
      ≤ digitalMDist m κ κ id (Function.const A a₀) :=
        digitalMapMCat_le_digitalMDist_const m κ κ id a₀
    _ = digitalMDist m κ κ (Prod.fst ∘ fun a ↦ (a, a₀)) (Prod.snd ∘ fun a ↦ (a, a₀)) := rfl
    _ ≤ digitalMDist m (κ ⊠ κ) κ Prod.fst Prod.snd :=
        digitalMDist_comp_right_le m κ Prod.fst Prod.snd
          ((digitalContinuous_id κ).prodMk (digitalContinuous_const κ κ a₀))
    _ = digitalMTC m κ := (digitalMTC_eq_digitalMDist_fst_snd m κ).symm

/-- Sharpness of `[Nonempty A]` in `digitalMCat_le_digitalMTC`: on an empty vertex type `A` for
`1 ≤ m`, `digitalMCat m κ = ⊤` whereas `digitalMTC m κ = 0`. -/
theorem not_digitalMCat_le_digitalMTC_of_isEmpty {m : ℕ} (hm : 1 ≤ m) {A : Type*} [IsEmpty A]
    (κ : SimpleGraph A) :
    digitalMCat m κ = ⊤ ∧ digitalMTC m κ = 0 ∧ ¬ digitalMCat m κ ≤ digitalMTC m κ := by
  have hcat : digitalMCat m κ = ⊤ := by
    rw [eq_top_iff]
    refine le_digitalMCat_iff.mpr fun q ⟨X, _, hX⟩ ↦ False.elim ?_
    let φ : ↥((∅ : Finset (Fin m → ℤ)) : Set (Fin m → ℤ)) → X 0 :=
      fun x ↦ False.elim (by simpa using x.2)
    have hφ : DigitalContinuous ((digitalGridGraph m 1).induce ((∅ : Finset (Fin m
      → ℤ)) : Set (Fin m → ℤ)))
        (κ.induce (X 0)) φ := fun x ↦ False.elim (by simpa using x.2)
    obtain ⟨c, _⟩ := hX 0 ∅ 1 le_rfl hm φ hφ
    exact isEmptyElim c
  have htc : digitalMTC m κ = 0 := by
    rw [digitalMTC_eq_digitalMDist_fst_snd, digitalMDist_eq_zero_iff]
    intro P _ _ _ φ _
    have _ : IsEmpty ↥(P : Set (Fin m → ℤ)) := ⟨fun x ↦ isEmptyElim (φ x).1⟩
    exact digitalHomotopic_of_isEmpty
  exact ⟨hcat, htc, by rw [hcat, htc]; simp⟩

/-- For digitally $(\kappa, \mu)$-continuous maps `h, k : A → B` into a preconnected target
`(B, μ)`, `digitalMDist m κ μ h k ≤ digitalMTC m κ`. -/
theorem digitalMDist_le_digitalMTC (m : ℕ) {A B : Type*} (κ : SimpleGraph A)
    {μ : SimpleGraph B} (hconn : μ.Preconnected) {h k : A → B}
    (hh : DigitalContinuous κ μ h) (hk : DigitalContinuous κ μ k) :
    digitalMDist m κ μ h k ≤ digitalMTC m κ := by
  by_cases hA : Nonempty A
  · exact (digitalMDist_le_digitalMCat m κ hconn hh hk).trans (digitalMCat_le_digitalMTC m κ)
  · have _ : IsEmpty A := not_nonempty_iff.mp hA
    have h0 : digitalMDist m κ μ h k = 0 :=
      (digitalMDist_eq_zero_iff m κ μ h k).mpr fun P _ _ _ φ _ ↦ by
        have _ : IsEmpty ↥(P : Set (Fin m → ℤ)) := ⟨fun x ↦ isEmptyElim (φ x)⟩
        exact digitalHomotopic_of_isEmpty
    rw [h0]
    exact bot_le

/-- On any preconnected digital image `(A, κ)`, `digitalMTC m κ ≤ digitalMCat m (κ ⊠ κ)`. -/
theorem digitalMTC_le_digitalMCat_prod (m : ℕ) {A : Type*} {κ : SimpleGraph A}
    (hconn : κ.Preconnected) :
    digitalMTC m κ ≤ digitalMCat m (κ ⊠ κ) := by
  rw [digitalMTC_eq_digitalMDist_fst_snd]
  exact digitalMDist_le_digitalMCat m (κ ⊠ κ) hconn
    (digitalContinuous_fst κ κ) (digitalContinuous_snd κ κ)

/-- Sandwich chain `digitalMDist m κ μ h k ≤ digitalMCat m κ ≤ digitalMTC m κ ≤
digitalMCat m (κ ⊠ κ)` for digitally continuous maps `h, k : A → B` from a connected digital image
`(A, κ)` into a preconnected target `(B, μ)`. -/
theorem digitalMDist_le_digitalMCat_le_digitalMTC_le_prod (m : ℕ) {A B : Type*}
    {κ : SimpleGraph A} {μ : SimpleGraph B} (hconnA : κ.Connected) (hconnB : μ.Preconnected)
    {h k : A → B} (hh : DigitalContinuous κ μ h) (hk : DigitalContinuous κ μ k) :
    digitalMDist m κ μ h k ≤ digitalMCat m κ ∧
      digitalMCat m κ ≤ digitalMTC m κ ∧
      digitalMTC m κ ≤ digitalMCat m (κ ⊠ κ) := by
  have _ := hconnA.nonempty
  exact ⟨digitalMDist_le_digitalMCat m κ hconnB hh hk,
    digitalMCat_le_digitalMTC m κ,
    digitalMTC_le_digitalMCat_prod m hconnA.preconnected⟩

end DigitalMCatAndMTC

/-! ### 3. Map $m$-Category, Submultiplicativity, and Digital Fibrations (Section 3.2) -/

section MapMCatAndFibrationMTC

/-- Disconnected-codomain counterexample to `digitalMapMCat = digitalMDist _ (const c)`: on
`A = {![0], ![2]} ⊆ ℤ¹` under `digitalGridGraph 1 1` with `h = id` and `m = 1`, `digitalMapMCat 1 κ
κ id ≤ 1`
whereas `digitalMDist 1 κ κ id (Function.const _ c) = ⊤`. -/
theorem exists_disconnected_digitalMapMCat_ne_digitalMDist_const :
    let A : Finset (Fin 1 → ℤ) := {![0], ![2]}
    let κ : SimpleGraph ↥(A : Set (Fin 1 → ℤ)) :=
      (digitalGridGraph 1 1).induce (A : Set (Fin 1 → ℤ))
    ∃ c : ↥(A : Set (Fin 1 → ℤ)),
      digitalMapMCat 1 κ κ id ≤ 1 ∧
        digitalMDist 1 κ κ id (Function.const _ c) = ⊤ ∧
        digitalMapMCat 1 κ κ id ≠ digitalMDist 1 κ κ id (Function.const _ c) := by
  intro A κ
  let c₀ : ↥(A : Set (Fin 1 → ℤ)) := ⟨![0], Finset.mem_coe.mpr (by simp [A])⟩
  let c₂ : ↥(A : Set (Fin 1 → ℤ)) := ⟨![2], Finset.mem_coe.mpr (by simp [A])⟩
  have hsing (S : Set ↥(A : Set (Fin 1 → ℤ))) (c : ↥(A : Set (Fin 1 → ℤ))) (hS : S = {c}) :
      DigitalMNullhomotopic 1 (κ.induce S) κ (fun x ↦ id x.1) := by
    subst hS
    have heq : (fun x : ({c} : Set ↥(A : Set (Fin 1 → ℤ))) ↦ id x.1) = Function.const _ c :=
      funext fun x ↦ x.2
    rw [heq]
    exact digitalMNullhomotopic_of_digitalNullhomotopic (digitalNullhomotopic_const _ κ c)
  have hle : digitalMapMCat 1 κ κ id ≤ (1 : ℕ∞) := by
    rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, digitalMapMCat_le_coe_iff]
    refine ⟨fun j ↦ if j = 0 then {c₀} else {c₂}, ?_, fun j ↦ ?_⟩
    · ext u
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      have hu_mem : u.1 ∈ ({![0], ![2]} : Finset (Fin 1 → ℤ)) := Finset.mem_coe.mp u.2
      have hu : u.1 = ![0] ∨ u.1 = ![2] := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hu_mem
      rcases hu with hu | hu
      · have huc : u = c₀ := Subtype.ext hu
        exact ⟨0, by simp [huc]⟩
      · have huc : u = c₂ := Subtype.ext hu
        exact ⟨1, by simp [huc]⟩
    · by_cases hj : j = 0
      · exact hsing _ c₀ (by simp [hj])
      · exact hsing _ c₂ (by simp [hj])
  have htop : digitalMDist 1 κ κ id (Function.const _ c₀) = ⊤ :=
    digitalMDist_eq_top_of_not_reachable (a₀ := c₂) le_rfl κ fun hr ↦
      not_reachable_twoPointZero_twoPointTwo hr.symm
  refine ⟨c₀, hle, htop, fun heq ↦ ?_⟩
  rw [heq, htop] at hle
  exact absurd hle (by simp)

/-- Counterexample showing that `digitalMDist m κ μ h k ≤ digitalMapMCat m κ μ h` fails for
general `k`: on `digitalCircleEightGraph` at `m = 2`, the constant map `h` at
`digitalCircleEightBase` has `digitalMapMCat 2 _ _ h = 0`, whereas `digitalMDist 2 _ _ h id ≥ 1`. -/
theorem not_digitalMDist_le_digitalMapMCat_digitalCircleEight :
    digitalMapMCat 2 digitalCircleEightGraph digitalCircleEightGraph
        (Function.const _ digitalCircleEightBase) = 0 ∧
      1 ≤ digitalMDist 2 digitalCircleEightGraph digitalCircleEightGraph
        (Function.const _ digitalCircleEightBase) id := by
  refine ⟨?_, le_digitalMDist_iff.mpr fun q hq ↦ ?_⟩
  · rw [← nonpos_iff_eq_zero, show (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) from rfl, digitalMapMCat_le_coe_iff]
    exact ⟨fun _ ↦ Set.univ, Set.iUnion_const Set.univ, fun _ ↦
      digitalMNullhomotopic_of_digitalNullhomotopic
        (digitalNullhomotopic_const _ _ digitalCircleEightBase)⟩
  · rcases Nat.eq_zero_or_pos q with rfl | hpos
    · have hz : digitalMDist 2 digitalCircleEightGraph digitalCircleEightGraph
          (Function.const _ digitalCircleEightBase) id = 0 :=
        le_antisymm (digitalMDist_le_coe_iff.mpr hq) bot_le
      have hhom := (digitalMDist_eq_zero_iff_digitalHomotopic_of_iso_complex (m := 2) (p := 1)
        (P := digitalCircleEight) le_rfl (by decide)
        (Iso.refl : digitalCircleEightGraph ≃g digitalCircleEightGraph) digitalCircleEightGraph
        (Function.const _ digitalCircleEightBase) id).mp hz
      exact False.elim
        (not_digitalHomotopic_id_const_digitalCircleEight digitalCircleEightBase hhom.symm)
    · exact_mod_cast hpos

/-- Sharp repaired upper bound `digitalMDist m κ μ h k ≤ digitalMapMCat m κ μ h` when `μ` is
preconnected and `k` is digitally $(\kappa, \mu)$-$m$-nullhomotopic. -/
theorem digitalMDist_le_digitalMapMCat_of_digitalMNullhomotopic {m : ℕ} {A B : Type*}
    {κ : SimpleGraph A} {μ : SimpleGraph B} (hconn : μ.Preconnected) {h k : A → B}
    (hk : DigitalMNullhomotopic m κ μ k) :
    digitalMDist m κ μ h k ≤ digitalMapMCat m κ μ h :=
  le_digitalMapMCat_iff.mpr fun _ ⟨X, huniv, hX⟩ ↦
    digitalMDist_le_coe_iff.mpr ⟨X, huniv, fun j P p hp1 hpm φ hφ ↦
      (hX j P p hp1 hpm φ hφ).digitalHomotopic_of_preconnected hconn
        ((hk.comp_right (digitalContinuous_subtypeVal κ (X j))) P p hp1 hpm φ hφ)⟩

/-- Submultiplicative map-$m$-category upper bound into a preconnected target `(B, μ)`:
`digitalMDist m κ μ h k + 1 ≤ (digitalMapMCat m κ μ h + 1) * (digitalMapMCat m κ μ k + 1)`. -/
theorem digitalMDist_add_one_le_mul_digitalMapMCat (m : ℕ) {A B : Type*} (κ : SimpleGraph A)
    {μ : SimpleGraph B} (hconn : μ.Preconnected) (h k : A → B) :
    digitalMDist m κ μ h k + 1 ≤
      (digitalMapMCat m κ μ h + 1) * (digitalMapMCat m κ μ k + 1) := by
  by_cases htop₁ : digitalMapMCat m κ μ h = ⊤
  · rw [htop₁, top_add, ENat.top_mul (by simp)]
    exact le_top
  · by_cases htop₂ : digitalMapMCat m κ μ k = ⊤
    · rw [htop₂, top_add, ENat.mul_top (by simp)]
      exact le_top
    · obtain ⟨q₁, hq₁⟩ := ENat.ne_top_iff_exists.mp htop₁
      obtain ⟨q₂, hq₂⟩ := ENat.ne_top_iff_exists.mp htop₂
      obtain ⟨X, hXuniv, hX⟩ := digitalMapMCat_le_coe_iff.mp (le_of_eq hq₁.symm)
      obtain ⟨Y, hYuniv, hY⟩ := digitalMapMCat_le_coe_iff.mp (le_of_eq hq₂.symm)
      let N : ℕ := (q₁ + 1) * (q₂ + 1)
      have hNpos : 1 ≤ N := Nat.mul_pos (Nat.succ_pos q₁) (Nat.succ_pos q₂)
      let q : ℕ := N - 1
      have hqN : q + 1 = (q₁ + 1) * (q₂ + 1) := Nat.sub_add_cancel hNpos
      let e : Fin (q + 1) ≃ Fin (q₁ + 1) × Fin (q₂ + 1) :=
        (finCongr hqN).trans finProdFinEquiv.symm
      have hcov : HasDigitalMDistCover m κ μ h k q := by
        refine ⟨fun r ↦ X (e r).1 ∩ Y (e r).2, ?_, fun r P p hp1 hpm φ hφ ↦ ?_⟩
        · ext a
          simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_univ, iff_true]
          obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hXuniv.symm ▸ Set.mem_univ a)
          obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hYuniv.symm ▸ Set.mem_univ a)
          exact ⟨e.symm (i, j), by simpa using And.intro hi hj⟩
        · have hι₁ : DigitalContinuous (κ.induce (X (e r).1 ∩ Y (e r).2))
              (κ.induce (X (e r).1)) (fun u ↦ ⟨u.1, u.2.1⟩) := fun _ _ hadj ↦ Or.inr hadj
          have hι₂ : DigitalContinuous (κ.induce (X (e r).1 ∩ Y (e r).2))
              (κ.induce (Y (e r).2)) (fun u ↦ ⟨u.1, u.2.2⟩) := fun _ _ hadj ↦ Or.inr hadj
          exact ((hX (e r).1).comp_right hι₁ P p hp1 hpm φ hφ).digitalHomotopic_of_preconnected
            hconn ((hY (e r).2).comp_right hι₂ P p hp1 hpm φ hφ)
      have hle : digitalMDist m κ μ h k + 1 ≤ ((q + 1 : ℕ) : ℕ∞) := by
        simpa [Nat.cast_add, Nat.cast_one] using
          add_le_add_right (digitalMDist_le_coe_iff.mpr hcov) (1 : ℕ∞)
      rw [← hq₁, ← hq₂]
      exact hle.trans_eq (by rw [hqN]; push_cast; rfl)

/-- Digital map $m$-category `digitalMapMCat m κ μ h` vanishes iff `h` is digitally
$(\kappa, \mu)$-$m$-nullhomotopic. -/
theorem digitalMapMCat_eq_zero_iff (m : ℕ) {A B : Type*} (κ : SimpleGraph A) (μ : SimpleGraph B)
    (h : A → B) : digitalMapMCat m κ μ h = 0 ↔ DigitalMNullhomotopic m κ μ h := by
  rw [← nonpos_iff_eq_zero, show (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) from rfl,
    digitalMapMCat_le_coe_iff, hasDigitalMapMCatCover_iff]
  refine ⟨fun ⟨X, hcov, hX⟩ ↦
    digitalMNullhomotopic_of_induce_eq_univ (finOne_iUnion_eq_univ hcov) (hX 0),
    fun H ↦ ⟨fun _ ↦ Set.univ, Set.iUnion_const Set.univ,
      fun _ ↦ H.comp_right (digitalContinuous_subtypeVal κ Set.univ)⟩⟩

/-- Every digitally $(\kappa, \mu)$-nullhomotopic map `h` satisfies `digitalMapMCat m κ μ h = 0`. -/
theorem digitalMapMCat_eq_zero_of_digitalNullhomotopic (m : ℕ) {A B : Type*} {κ : SimpleGraph A}
    {μ : SimpleGraph B} {h : A → B} (hh : DigitalNullhomotopic κ μ h) :
    digitalMapMCat m κ μ h = 0 :=
  (digitalMapMCat_eq_zero_iff m κ μ h).mpr (digitalMNullhomotopic_of_digitalNullhomotopic hh)

/-- Every digitally continuous map out of a digitally contractible domain `(A, κ)` has digital map
$m$-category `0`. -/
theorem digitalMapMCat_eq_zero_of_domain_digitalContractible (m : ℕ) {A B : Type*}
    {κ : SimpleGraph A} {μ : SimpleGraph B} (hc : DigitalContractible κ) {h : A → B}
    (hh : DigitalContinuous κ μ h) : digitalMapMCat m κ μ h = 0 :=
  digitalMapMCat_eq_zero_of_digitalNullhomotopic m (hc.digitalNullhomotopic_of_domain hh)

/-- Every digitally continuous map into a digitally contractible codomain `(B, μ)` has digital map
$m$-category `0`. -/
theorem digitalMapMCat_eq_zero_of_codomain_digitalContractible (m : ℕ) {A B : Type*}
    {κ : SimpleGraph A} {μ : SimpleGraph B} (hc : DigitalContractible μ) {h : A → B}
    (hh : DigitalContinuous κ μ h) : digitalMapMCat m κ μ h = 0 :=
  digitalMapMCat_eq_zero_of_digitalNullhomotopic m (hc.digitalNullhomotopic_of_codomain hh)

/-- The digital map $m$-category of the diagonal `Function.diag : A → A × A` into `κ ⊠ κ` equals
`digitalMCat m κ`. -/
theorem digitalMapMCat_diag (m : ℕ) {A : Type*} (κ : SimpleGraph A) :
    digitalMapMCat m κ (κ ⊠ κ) Function.diag = digitalMCat m κ := by
  refine le_antisymm ?_ ?_
  · exact le_digitalMCat_iff.mpr fun _ ⟨X, huniv, hX⟩ ↦
      digitalMapMCat_le_coe_iff.mpr ⟨X, huniv, fun j ↦
        DigitalMNullhomotopic.comp_left (h := fun x : X j ↦ id x.1)
          (digitalContinuous_diag κ) (hX j)⟩
  · exact le_digitalMapMCat_iff.mpr fun _ ⟨X, huniv, hX⟩ ↦
      digitalMCat_le_coe_iff.mpr ⟨X, huniv, fun j ↦
        DigitalMNullhomotopic.comp_left (h := fun x : X j ↦ Function.diag x.1)
          (digitalContinuous_fst κ κ) (hX j)⟩

/-- For any digital fibration `IsDigitalFibration κ μ h` and digitally $(\kappa, \mu)$-continuous
map `k : E → B`, `digitalMDist m κ μ h k ≤ digitalMapMTC m κ μ h`. -/
theorem digitalMDist_le_digitalMapMTC_of_isDigitalFibration {E B : Type*} {κ : SimpleGraph E}
    {μ : SimpleGraph B} {h k : E → B} (hf : IsDigitalFibration κ μ h)
    (hk : DigitalContinuous κ μ k) (m : ℕ) :
    digitalMDist m κ μ h k ≤ digitalMapMTC m κ μ h := by
  calc digitalMDist m κ μ h k
      = digitalMDist m κ μ ((h ∘ Prod.fst) ∘ fun e ↦ (e, k e))
          (Prod.snd ∘ fun e ↦ (e, k e)) := rfl
    _ ≤ digitalMDist m (κ ⊠ μ) μ (h ∘ Prod.fst) Prod.snd :=
        digitalMDist_comp_right_le m μ (h ∘ Prod.fst) Prod.snd
          ((digitalContinuous_id κ).prodMk hk)
    _ = digitalMapMTC m κ μ h :=
        (digitalMapMTC_eq_digitalMDist_of_isDigitalFibration hf m).symm

/-- For any digital fibration `IsDigitalFibration κ μ h`, the domain-product map $m$-complexity
`digitalDomMapMTC m κ μ h` never exceeds `digitalMapMTC m κ μ h`. -/
theorem digitalDomMapMTC_le_digitalMapMTC_of_isDigitalFibration {E B : Type*} {κ : SimpleGraph E}
    {μ : SimpleGraph B} {h : E → B} (hf : IsDigitalFibration κ μ h) (m : ℕ) :
    digitalDomMapMTC m κ μ h ≤ digitalMapMTC m κ μ h := by
  rw [digitalDomMapMTC_def, digitalMapMTC_eq_digitalMDist_of_isDigitalFibration hf m]
  exact digitalMDist_comp_right_le m μ (h ∘ Prod.fst) Prod.snd
    ((digitalContinuous_id κ).prodMap hf.digitalContinuous)

/-- When a digital fibration `IsDigitalFibration κ μ h` admits a digital homotopy section
`s : B → E` with `h ∘ s ≃ id`, `digitalDomMapMTC m κ μ h` coincides with `digitalMapMTC m κ μ h`. -/
theorem digitalDomMapMTC_eq_digitalMapMTC_of_section {E B : Type*}
    {κ : SimpleGraph E} {μ : SimpleGraph B} {h : E → B} (hf : IsDigitalFibration κ μ h)
    (hsec : ∃ s : B → E, DigitalContinuous μ κ s ∧ DigitalHomotopic μ μ (h ∘ s) id) (m : ℕ) :
    digitalDomMapMTC m κ μ h = digitalMapMTC m κ μ h := by
  refine le_antisymm (digitalDomMapMTC_le_digitalMapMTC_of_isDigitalFibration hf m) ?_
  obtain ⟨s, hs, hhs⟩ := hsec
  calc digitalMapMTC m κ μ h
      = digitalMDist m (κ ⊠ μ) μ (h ∘ Prod.fst) Prod.snd :=
        digitalMapMTC_eq_digitalMDist_of_isDigitalFibration hf m
    _ = digitalMDist m (κ ⊠ μ) μ ((h ∘ Prod.fst) ∘ Prod.map id s)
          ((h ∘ Prod.snd) ∘ Prod.map id s) :=
        digitalMDist_congr m
          (DigitalHomotopic.refl (hf.digitalContinuous.comp (digitalContinuous_fst κ μ)))
          (hhs.symm.comp_right (digitalContinuous_snd κ μ))
    _ ≤ digitalMDist m (κ ⊠ κ) μ (h ∘ Prod.fst) (h ∘ Prod.snd) :=
        digitalMDist_comp_right_le m μ (h ∘ Prod.fst) (h ∘ Prod.snd)
          ((digitalContinuous_id κ).prodMap hs)
    _ = digitalDomMapMTC m κ μ h := (digitalDomMapMTC_def m κ μ h).symm

/-- Counterexample separating `digitalDomMapMTC` from `digitalMapMTC` on a surjective digital
fibration: the periodic covering `digitalCircleEightCover : ℤ → C_8` satisfies
`digitalDomMapMTC 2 _ _ digitalCircleEightCover = 0` while
`1 ≤ digitalMapMTC 2 _ _ digitalCircleEightCover`. -/
theorem digitalDomMapMTC_ne_digitalMapMTC_digitalCircleEightCover :
    IsDigitalFibration intLineGraph digitalCircleEightGraph digitalCircleEightCover ∧
      Function.Surjective digitalCircleEightCover ∧
      digitalDomMapMTC 2 intLineGraph digitalCircleEightGraph digitalCircleEightCover = 0 ∧
      1 ≤ digitalMapMTC 2 intLineGraph digitalCircleEightGraph digitalCircleEightCover := by
  have hdom :
      digitalDomMapMTC 2 intLineGraph digitalCircleEightGraph digitalCircleEightCover = 0 := by
    rw [digitalDomMapMTC_def, digitalMDist_eq_zero_iff]
    refine DigitalMHomotopic.comp_left digitalContinuous_digitalCircleEightCover
      (fun P p hp1 hp2 φ hφ ↦ ?_)
    exact (digitalMNullhomotopic_intLineGraph (digitalContinuous_fst intLineGraph intLineGraph)
      P p hp1 hp2 φ hφ).digitalHomotopic_of_preconnected preconnected_intLineGraph
      (digitalMNullhomotopic_intLineGraph (digitalContinuous_snd intLineGraph intLineGraph)
        P p hp1 hp2 φ hφ)
  have hbase : digitalCircleEightCover 0 = digitalCircleEightBase :=
    Subtype.ext (by rw [digitalCircleEightCover_apply, Int.cast_zero,
      digitalCircleEightZModIso_coe_apply, digitalCircleEightBase_coe])
  have hmtc :
      1 ≤ digitalMapMTC 2 intLineGraph digitalCircleEightGraph digitalCircleEightCover := by
    rw [digitalMapMTC_eq_digitalMDist_of_isDigitalFibration
      isDigitalFibration_digitalCircleEightCover 2]
    calc (1 : ℕ∞)
        ≤ digitalMDist 2 digitalCircleEightGraph digitalCircleEightGraph
            (Function.const _ digitalCircleEightBase) id :=
          not_digitalMDist_le_digitalMapMCat_digitalCircleEight.2
      _ = digitalMDist 2 digitalCircleEightGraph digitalCircleEightGraph
            ((digitalCircleEightCover ∘ Prod.fst) ∘ fun x ↦ ((0 : ℤ), x))
            (Prod.snd ∘ fun x ↦ ((0 : ℤ), x)) := by
          rw [show ((digitalCircleEightCover ∘ Prod.fst) ∘ fun x ↦ ((0 : ℤ), x)) =
            Function.const _ digitalCircleEightBase from funext fun _ ↦ hbase]; rfl
      _ ≤ digitalMDist 2 (intLineGraph ⊠ digitalCircleEightGraph) digitalCircleEightGraph
            (digitalCircleEightCover ∘ Prod.fst) Prod.snd :=
          digitalMDist_comp_right_le 2 digitalCircleEightGraph
            (digitalCircleEightCover ∘ Prod.fst) Prod.snd
            ((digitalContinuous_const _ intLineGraph 0).prodMk (digitalContinuous_id _))
  exact ⟨isDigitalFibration_digitalCircleEightCover, surjective_digitalCircleEightCover,
    hdom, hmtc⟩

/-- Counterexample showing that `digitalDomMapMTC` fails to bound `digitalMDist m κ μ h k` even for
a surjective digital fibration `h`: on `E = ℤ × C_8` with `h = digitalCircleEightCover ∘ Prod.fst`
and `k = Prod.snd`, `digitalDomMapMTC 2 _ _ h = 0` while `1 ≤ digitalMDist 2 _ _ h k`. -/
theorem not_digitalMDist_le_digitalDomMapMTC_digitalCircleEightCover :
    let κE := intLineGraph ⊠ digitalCircleEightGraph
    let h : ℤ × ↥(digitalCircleEight : Set (Fin 2 → ℤ)) →
      ↥(digitalCircleEight : Set (Fin 2 → ℤ)) := digitalCircleEightCover ∘ Prod.fst
    let k : ℤ × ↥(digitalCircleEight : Set (Fin 2 → ℤ)) →
      ↥(digitalCircleEight : Set (Fin 2 → ℤ)) := Prod.snd
    IsDigitalFibration κE digitalCircleEightGraph h ∧
      Function.Surjective h ∧
      DigitalContinuous κE digitalCircleEightGraph k ∧
      digitalDomMapMTC 2 κE digitalCircleEightGraph h = 0 ∧
      1 ≤ digitalMDist 2 κE digitalCircleEightGraph h k := by
  intro κE h k
  have hf : IsDigitalFibration κE digitalCircleEightGraph h :=
    isDigitalFibration_digitalCircleEightCover.comp
      (isDigitalFibration_fst intLineGraph digitalCircleEightGraph)
  have hsurj : Function.Surjective h :=
    have _ : Nonempty ↥(digitalCircleEight : Set (Fin 2 → ℤ)) := ⟨digitalCircleEightBase⟩
    surjective_digitalCircleEightCover.comp Prod.fst_surjective
  have hdom : digitalDomMapMTC 2 κE digitalCircleEightGraph h = 0 := by
    rw [digitalDomMapMTC_def, digitalMDist_eq_zero_iff]
    have h₁ : DigitalContinuous (κE ⊠ κE) intLineGraph (Prod.fst ∘ Prod.fst) :=
      (digitalContinuous_fst intLineGraph digitalCircleEightGraph).comp
        (digitalContinuous_fst κE κE)
    have h₂ : DigitalContinuous (κE ⊠ κE) intLineGraph (Prod.fst ∘ Prod.snd) :=
      (digitalContinuous_fst intLineGraph digitalCircleEightGraph).comp
        (digitalContinuous_snd κE κE)
    change DigitalMHomotopic 2 (κE ⊠ κE) digitalCircleEightGraph
      (digitalCircleEightCover ∘ (Prod.fst ∘ Prod.fst))
      (digitalCircleEightCover ∘ (Prod.fst ∘ Prod.snd))
    exact DigitalMHomotopic.comp_left digitalContinuous_digitalCircleEightCover
      (fun P p hp1 hp2 φ hφ ↦
        (digitalMNullhomotopic_intLineGraph h₁ P p hp1 hp2 φ hφ).digitalHomotopic_of_preconnected
          preconnected_intLineGraph (digitalMNullhomotopic_intLineGraph h₂ P p hp1 hp2 φ hφ))
  have hdist : 1 ≤ digitalMDist 2 κE digitalCircleEightGraph h k := by
    rw [← digitalMapMTC_eq_digitalMDist_of_isDigitalFibration
      isDigitalFibration_digitalCircleEightCover 2]
    exact digitalDomMapMTC_ne_digitalMapMTC_digitalCircleEightCover.2.2.2
  exact ⟨hf, hsurj, digitalContinuous_snd intLineGraph digitalCircleEightGraph, hdom, hdist⟩

end MapMCatAndFibrationMTC

end Papers.arxiv_2408_15596
