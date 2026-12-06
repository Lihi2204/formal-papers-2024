module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hartmut Führ, Max Getter, "Energy
   Propagation in Scattering Convolution Networks Can Be Arbitrarily Slow", arXiv:2406.05121v2,
   https://arxiv.org/abs/2406.05121, DOI: https://doi.org/10.1016/j.acha.2025.101790. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05121.Defs
import Papers.arxiv_2406_05121.FourierOperators
import Papers.arxiv_2406_05121.ParsevalFrame

/-!
# Path Decompositions, Energy Remainder Recurrences, and Windowed Scattering

Countable path-set decompositions, $\ell^2$-summability of scattering and windowed propagators,
layer-by-layer energy remainder recurrences, the scattering energy decomposition (Proposition 1.3),
monotone convergence of the energy remainder, norm-preservation criterion for the windowed
scattering transform $\mathcal{S}[\mathfrak{F}]$, and low-pass feature non-triviality for
`arXiv:2406.05121v2` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_05121.pathSetSuccEquiv`, `pathSetSuccSnocEquiv`, `allPathsEquivSigma`,
  `countable_pathSet`, `countable_allPaths`: path-set equivalences and countability.
* `Papers.arxiv_2406_05121.energyRemainder_le_norm_sq`, `energyRemainder_succ_cons`,
  `energyRemainder_succ_append`: energy remainder bounds and recurrences.
* `Papers.arxiv_2406_05121.memℓp_pathPropagator_of_subset`, `memℓp_pathPropagator`,
  `memℓp_windowedPathPropagator_of_subset_pathSet`, `energy_decomposition`,
  `antitone_energyRemainder`: layer-by-layer energy decomposition (Proposition 1.3).
* `Papers.arxiv_2406_05121.scatteringTransform`, `tendsto_energyRemainder`,
  `norm_scatteringTransform_le`, `tendsto_energyRemainder_zero_iff_norm_scatteringTransform_eq`,
  `windowed_modulus_ne_zero_of_fourier_zero_ne_zero`: windowed scattering transform
  $\mathcal{S}[\mathfrak{F}]$, energy conservation equivalence, and low-pass non-triviality.

## Source correspondence

* Section 1.5 (`ACHA_FuGe25.tex`, lines 356–432): path-set decompositions,
  Proposition 1.3 (`\label{prop: Energy decomposition and norm-preservation of S}`, lines
  389–406), and low-pass feature non-triviality (lines 429–431).

## Formalization notes

None in this module.
-/

public section
noncomputable section

namespace Papers.arxiv_2406_05121

open MeasureTheory Complex Set Filter FourierTransform
open scoped Topology FourierTransform InnerProductSpace ENNReal

/-! ### Path Decompositions and Countability -/

/-- Head-tail decomposition equivalence $\Phi^{N+1} \simeq \Phi \times \Phi^N$ via
$(\psi, p) \mapsto \psi :: p$. -/
def pathSetSuccEquiv {d : ℕ} (Φ : Set (FilterFun d)) (N : ℕ) :
    pathSet Φ (N + 1) ≃ Φ × pathSet Φ N where
  toFun
    | ⟨[], hp⟩ => False.elim (Nat.succ_ne_zero N (mem_pathSet_iff.mp hp).1.symm)
    | ⟨ψ :: p, hp⟩ =>
      let hp' := mem_pathSet_iff.mp hp
      (⟨ψ, hp'.2 ψ List.mem_cons_self⟩,
        ⟨p, mem_pathSet_iff.mpr ⟨Nat.succ.inj hp'.1,
          fun φ hφ ↦ hp'.2 φ (List.mem_cons_of_mem ψ hφ)⟩⟩)
  invFun qp :=
    let hp := mem_pathSet_iff.mp qp.2.2
    ⟨qp.1.1 :: qp.2.1, mem_pathSet_iff.mpr ⟨by simp [hp.1], fun φ hφ ↦ by
      rcases List.mem_cons.mp hφ with rfl | hmem
      · exact qp.1.2
      · exact hp.2 φ hmem⟩⟩
  left_inv
    | ⟨[], hp⟩ => False.elim (Nat.succ_ne_zero N (mem_pathSet_iff.mp hp).1.symm)
    | ⟨_ :: _, _⟩ => rfl
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl

/-- Underlying path of the inverse head-tail equivalence on $(\psi, p)$. -/
@[simp]
theorem pathSetSuccEquiv_symm_val {d : ℕ} (Φ : Set (FilterFun d)) (N : ℕ)
    (qp : Φ × pathSet Φ N) :
    ((pathSetSuccEquiv Φ N).symm qp).1 = qp.1.1 :: qp.2.1 := by
  rfl

private lemma ne_nil_of_mem_pathSet_succ {d : ℕ} {Φ : Set (FilterFun d)} {N : ℕ}
    {p : ScatPath d} (hp : p ∈ pathSet Φ (N + 1)) : p ≠ [] := by
  rintro rfl
  exact Nat.succ_ne_zero N (mem_pathSet_iff.mp hp).1.symm

/-- Init-last decomposition equivalence $\Phi^{N+1} \simeq \Phi^N \times \Phi$ via
$(p, \psi) \mapsto p \mathbin{+\!\!+} [\psi]$. -/
def pathSetSuccSnocEquiv {d : ℕ} (Φ : Set (FilterFun d)) (N : ℕ) :
    pathSet Φ (N + 1) ≃ pathSet Φ N × Φ where
  toFun p :=
    let hp := mem_pathSet_iff.mp p.2
    have hne := ne_nil_of_mem_pathSet_succ p.2
    (⟨p.1.dropLast, mem_pathSet_iff.mpr ⟨by rw [List.length_dropLast, hp.1, Nat.add_sub_cancel],
      fun φ hφ ↦ hp.2 φ (List.dropLast_subset p.1 hφ)⟩⟩,
      ⟨p.1.getLast hne, hp.2 _ (List.getLast_mem hne)⟩)
  invFun pq :=
    let hp := mem_pathSet_iff.mp pq.1.2
    ⟨pq.1.1 ++ [pq.2.1], mem_pathSet_iff.mpr ⟨by simp [hp.1], fun φ hφ ↦ by
      rcases List.mem_append.mp hφ with hmem | hmem
      · exact hp.2 φ hmem
      · exact (List.mem_singleton.mp hmem) ▸ pq.2.2⟩⟩
  left_inv p := Subtype.ext (List.dropLast_append_getLast (ne_nil_of_mem_pathSet_succ p.2))
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦
    Prod.ext (Subtype.ext List.dropLast_concat) (Subtype.ext List.getLast_concat)

/-- Underlying path of the inverse init-last equivalence on $(p, \psi)$. -/
@[simp]
theorem pathSetSuccSnocEquiv_symm_val {d : ℕ} (Φ : Set (FilterFun d)) (N : ℕ)
    (pq : pathSet Φ N × Φ) :
    ((pathSetSuccSnocEquiv Φ N).symm pq).1 = pq.1.1 ++ [pq.2.1] := by
  rfl

/-- Length-stratified decomposition $\mathcal{P}_\Psi \simeq \bigsqcup_{N \in \mathbb{N}} \Psi^N$
of all finite-length scattering paths. -/
def allPathsEquivSigma {d : ℕ} (Ψ : Set (FilterFun d)) :
    allPaths Ψ ≃ Σ N : ℕ, pathSet Ψ N where
  toFun p := ⟨p.1.length, ⟨p.1, mem_pathSet_iff.mpr ⟨rfl, mem_allPaths_iff.mp p.2⟩⟩⟩
  invFun np := ⟨np.2.1, mem_allPaths_iff.mpr (mem_pathSet_iff.mp np.2.2).2⟩
  left_inv _ := rfl
  right_inv := fun ⟨N, ⟨p, hp⟩⟩ ↦ by
    have hlen : p.length = N := (mem_pathSet_iff.mp hp).1
    subst hlen; rfl

/-- Underlying path of the inverse length-stratified equivalence. -/
@[simp]
theorem allPathsEquivSigma_symm_val {d : ℕ} (Ψ : Set (FilterFun d))
    (np : Σ N : ℕ, pathSet Ψ N) :
    ((allPathsEquivSigma Ψ).symm np).1 = np.2.1 := by
  rfl

/-- Countability of the depth-$N$ path set $\Phi^N$ when $\Phi$ is countable. -/
theorem countable_pathSet {d : ℕ} {Φ : Set (FilterFun d)} (hΦ : Φ.Countable) (N : ℕ) :
    (pathSet Φ N).Countable := by
  induction N with
  | zero => rw [pathSet_zero]; exact countable_singleton _
  | succ N ih =>
    have : Countable Φ := hΦ.to_subtype
    have : Countable (pathSet Φ N) := ih.to_subtype
    exact Set.countable_coe_iff.mp (Countable.of_equiv _ (pathSetSuccEquiv Φ N).symm)

/-- Countability of the set $\mathcal{P}_\Psi$ of all finite scattering paths when $\Psi$ is
countable. -/
theorem countable_allPaths {d : ℕ} {Ψ : Set (FilterFun d)} (hΨ : Ψ.Countable) :
    (allPaths Ψ).Countable := by
  have : ∀ N : ℕ, Countable (pathSet Ψ N) := fun N ↦ (countable_pathSet hΨ N).to_subtype
  exact Set.countable_coe_iff.mp (Countable.of_equiv _ (allPathsEquivSigma Ψ).symm)

/-! ### Shared $\ell^2$ and Energy Remainder Helpers -/

/-- Membership in $\ell^2(\iota; L^2(\mathbb{R}^d))$ is equivalent to summability of squared
$L^2$-norms. -/
theorem memℓp_two_iff_summable_sq {d : ℕ} {ι : Type*} {x : ι → L2Signal d} :
    Memℓp x 2 ↔ Summable (fun i ↦ ‖x i‖ ^ 2) := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp

/-- Squared $\ell^2$-norm identity $\|x\|_{\ell^2}^2 = \sum_i \|x_i\|_2^2$. -/
theorem norm_sq_lp2 {d : ℕ} {ι : Type*} (x : lp (fun _ : ι ↦ L2Signal d) 2) :
    ‖x‖ ^ 2 = ∑' i : ι, ‖x i‖ ^ 2 := by
  calc
    ‖x‖ ^ 2 = ‖x‖ ^ (2 : ℝ≥0∞).toReal := by norm_cast
    _ = ∑' i : ι, ‖x i‖ ^ (2 : ℝ≥0∞).toReal := lp.norm_rpow_eq_tsum (by simp) x
    _ = ∑' i : ι, ‖x i‖ ^ (2 : ℕ) := by norm_cast

/-- Non-negativity of the depth-$N$ scattering energy remainder $W_N[\Phi](f) \ge 0$. -/
theorem energyRemainder_nonneg {d : ℕ} (Φ : Set (FilterFun d)) (N : ℕ) (f : L2Signal d) :
    0 ≤ energyRemainder Φ N f := by
  rw [energyRemainder_def]
  exact tsum_nonneg fun _ ↦ sq_nonneg _

/-- Single-step square-summability and Bessel inequality
$\sum_{\psi \in \Phi} \|U[\psi]f\|_2^2 \le \|f\|_2^2$ for any subset
$\Phi \subseteq \mathfrak{F}$. -/
theorem summable_stepPropagator_norm_sq {d : ℕ} (χ : FilterFun d) (Ψ : Set (FilterFun d))
    [IsScatteringFilterBank χ Ψ] {Φ : Set (FilterFun d)} (hΦ : Φ ⊆ insert χ Ψ) (f : L2Signal d) :
    Summable (fun ψ : Φ ↦ ‖stepPropagator ψ.1 f‖ ^ 2) ∧
      (∑' ψ : Φ, ‖stepPropagator ψ.1 f‖ ^ 2) ≤ ‖f‖ ^ 2 := by
  have hfull := (isSemiDiscreteParsevalFrame_iff.mp (isSemiDiscreteParsevalFrame_insert χ Ψ)).2 f
  have hinj : Function.Injective (Set.inclusion hΦ) := Set.inclusion_injective hΦ
  have hterm : ∀ ψ : Φ, ‖stepPropagator ψ.1 f‖ ^ 2 = ‖convL2 f (Set.inclusion hΦ ψ).1‖ ^ 2 :=
    fun ψ ↦ by rw [stepPropagator_apply, norm_modulusL2]
  have hsumm : Summable (fun ψ : Φ ↦ ‖stepPropagator ψ.1 f‖ ^ 2) :=
    (hfull.summable.comp_injective hinj).congr fun ψ ↦ (hterm ψ).symm
  refine ⟨hsumm, ?_⟩
  rw [← hfull.tsum_eq]
  exact hsumm.tsum_le_tsum_of_inj (Set.inclusion hΦ) hinj (fun _ _ ↦ sq_nonneg _)
    (fun ψ ↦ (hterm ψ).le) hfull.summable

/-! ### Energy Remainder Recurrences, Energy Decomposition, and Scattering Transform -/

private lemma energyRemainder_succ_cons_step {d : ℕ} (χ : FilterFun d) (Ψ : Set (FilterFun d))
    [IsScatteringFilterBank χ Ψ] {Φ : Set (FilterFun d)} (hΦ : Φ ⊆ insert χ Ψ) (N : ℕ)
    (ih : ∀ g : L2Signal d,
      Summable (fun p : pathSet Φ N ↦ ‖pathPropagator p.1 g‖ ^ 2) ∧
        energyRemainder Φ N g ≤ ‖g‖ ^ 2)
    (f : L2Signal d) :
    Summable (fun p : pathSet Φ (N + 1) ↦ ‖pathPropagator p.1 f‖ ^ 2) ∧
      energyRemainder Φ (N + 1) f ≤ ‖f‖ ^ 2 ∧
      energyRemainder Φ (N + 1) f = ∑' ψ : Φ, energyRemainder Φ N (stepPropagator ψ.1 f) := by
  obtain ⟨hsumm_step, hle_step⟩ := summable_stepPropagator_norm_sq χ Ψ hΦ f
  have hle_sub : ∀ ψ : Φ,
      energyRemainder Φ N (stepPropagator ψ.1 f) ≤ ‖stepPropagator ψ.1 f‖ ^ 2 :=
    fun ψ ↦ (ih (stepPropagator ψ.1 f)).2
  have hsumm_rem : Summable (fun ψ : Φ ↦ energyRemainder Φ N (stepPropagator ψ.1 f)) :=
    Summable.of_nonneg_of_le (fun _ ↦ energyRemainder_nonneg Φ N _) hle_sub hsumm_step
  have hinner_summ : ∀ ψ : Φ,
      Summable (fun q : pathSet Φ N ↦
        ‖pathPropagator ((pathSetSuccEquiv Φ N).symm (ψ, q)).1 f‖ ^ 2) := fun ψ ↦
    ((ih (stepPropagator ψ.1 f)).1).congr fun q ↦ by
      rw [pathSetSuccEquiv_symm_val, pathPropagator_cons]
  have hinner_eq : ∀ ψ : Φ,
      (∑' q : pathSet Φ N, ‖pathPropagator ((pathSetSuccEquiv Φ N).symm (ψ, q)).1 f‖ ^ 2) =
        energyRemainder Φ N (stepPropagator ψ.1 f) := fun ψ ↦ by
    rw [energyRemainder_def]
    exact tsum_congr fun q ↦ by rw [pathSetSuccEquiv_symm_val, pathPropagator_cons]
  have hhas := hasSum_equiv_prod_nonneg (pathSetSuccEquiv Φ N).symm
    (g := fun p : pathSet Φ (N + 1) ↦ ‖pathPropagator p.1 f‖ ^ 2)
    (fun _ ↦ sq_nonneg _) hinner_summ
    (hsumm_rem.congr fun ψ ↦ (hinner_eq ψ).symm)
  have hrec : energyRemainder Φ (N + 1) f =
      ∑' ψ : Φ, energyRemainder Φ N (stepPropagator ψ.1 f) := by
    rw [energyRemainder_def, hhas.tsum_eq]
    exact tsum_congr hinner_eq
  refine ⟨hhas.summable, ?_, hrec⟩
  rw [hrec]
  exact (hsumm_rem.tsum_le_tsum hle_sub hsumm_step).trans hle_step

private lemma summable_pathPropagator_and_le {d : ℕ} (χ : FilterFun d) (Ψ : Set (FilterFun d))
    [IsScatteringFilterBank χ Ψ] {Φ : Set (FilterFun d)} (hΦ : Φ ⊆ insert χ Ψ) :
    ∀ (N : ℕ) (f : L2Signal d),
      Summable (fun p : pathSet Φ N ↦ ‖pathPropagator p.1 f‖ ^ 2) ∧
        energyRemainder Φ N f ≤ ‖f‖ ^ 2 ∧
        energyRemainder Φ (N + 1) f = ∑' ψ : Φ, energyRemainder Φ N (stepPropagator ψ.1 f) := by
  have hbase : ∀ (N : ℕ) (f : L2Signal d),
      Summable (fun p : pathSet Φ N ↦ ‖pathPropagator p.1 f‖ ^ 2) ∧
        energyRemainder Φ N f ≤ ‖f‖ ^ 2 := by
    intro N
    induction N with
    | zero =>
      intro f
      have hsub : Subsingleton (pathSet Φ 0) := ⟨fun ⟨p, hp⟩ ⟨q, hq⟩ ↦ Subtype.ext <| by
        rw [pathSet_zero, mem_singleton_iff] at hp hq; exact hp.trans hq.symm⟩
      have : Finite (pathSet Φ 0) := Finite.of_subsingleton
      exact ⟨Summable.of_finite, (energyRemainder_zero Φ f).le⟩
    | succ N ih =>
      intro f
      have hs := energyRemainder_succ_cons_step χ Ψ hΦ N ih f
      exact ⟨hs.1, hs.2.1⟩
  intro N f
  exact ⟨(hbase N f).1, (hbase N f).2, (energyRemainder_succ_cons_step χ Ψ hΦ N (hbase N) f).2.2⟩

/-- Square-summability of $\|U[p]f\|_2^2$ over $p \in \Phi^N$ for any subset
$\Phi \subseteq \mathfrak{F}$. -/
theorem summable_pathPropagator_sq {d : ℕ} (χ : FilterFun d) (Ψ : Set (FilterFun d))
    [IsScatteringFilterBank χ Ψ] {Φ : Set (FilterFun d)} (hΦ : Φ ⊆ insert χ Ψ) (N : ℕ)
    (f : L2Signal d) :
    Summable (fun p : pathSet Φ N ↦ ‖pathPropagator p.1 f‖ ^ 2) :=
  (summable_pathPropagator_and_le χ Ψ hΦ N f).1

/-- Energy remainder bound $W_N[\Phi](f) \le \|f\|_2^2$ for any filter subset
$\Phi \subseteq \mathfrak{F} = \{\chi\} \cup \Psi$. -/
theorem energyRemainder_le_norm_sq {d : ℕ} (χ : FilterFun d) (Ψ : Set (FilterFun d))
    [IsScatteringFilterBank χ Ψ] {Φ : Set (FilterFun d)} (hΦ : Φ ⊆ insert χ Ψ) (N : ℕ)
    (f : L2Signal d) :
    energyRemainder Φ N f ≤ ‖f‖ ^ 2 :=
  (summable_pathPropagator_and_le χ Ψ hΦ N f).2.1

/-- First-layer recurrence $W_{N+1}[\Phi](f) = \sum_{\psi \in \Phi} W_N[\Phi](U[\psi]f)$ for any
filter subset $\Phi \subseteq \mathfrak{F}$. -/
theorem energyRemainder_succ_cons {d : ℕ} (χ : FilterFun d) (Ψ : Set (FilterFun d))
    [IsScatteringFilterBank χ Ψ] {Φ : Set (FilterFun d)} (hΦ : Φ ⊆ insert χ Ψ) (N : ℕ)
    (f : L2Signal d) :
    energyRemainder Φ (N + 1) f = ∑' ψ : Φ, energyRemainder Φ N (stepPropagator ψ.1 f) :=
  (summable_pathPropagator_and_le χ Ψ hΦ N f).2.2

/-- Deepest-layer recurrence
$W_{N+1}[\Phi](f) = \sum_{p \in \Phi^N} \sum_{\psi \in \Phi} \|U[\psi](U[p]f)\|_2^2$ for any
filter subset $\Phi \subseteq \mathfrak{F}$. -/
theorem energyRemainder_succ_append {d : ℕ} (χ : FilterFun d) (Ψ : Set (FilterFun d))
    [IsScatteringFilterBank χ Ψ] {Φ : Set (FilterFun d)} (hΦ : Φ ⊆ insert χ Ψ) (N : ℕ)
    (f : L2Signal d) :
    energyRemainder Φ (N + 1) f =
      ∑' p : pathSet Φ N, ∑' ψ : Φ, ‖stepPropagator ψ.1 (pathPropagator p.1 f)‖ ^ 2 := by
  have hp_summ := summable_pathPropagator_sq χ Ψ hΦ N f
  have houter_summ :
      Summable (fun p : pathSet Φ N ↦ ∑' ψ : Φ, ‖stepPropagator ψ.1 (pathPropagator p.1 f)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _)
      (fun p ↦ (summable_stepPropagator_norm_sq χ Ψ hΦ (pathPropagator p.1 f)).2) hp_summ
  have hinner_summ : ∀ p : pathSet Φ N,
      Summable (fun ψ : Φ ↦
        ‖pathPropagator ((pathSetSuccSnocEquiv Φ N).symm (p, ψ)).1 f‖ ^ 2) := fun p ↦
    ((summable_stepPropagator_norm_sq χ Ψ hΦ (pathPropagator p.1 f)).1).congr fun ψ ↦ by
      rw [pathSetSuccSnocEquiv_symm_val, pathPropagator_append, pathPropagator_singleton]
  have hinner_eq : ∀ p : pathSet Φ N,
      (∑' ψ : Φ, ‖pathPropagator ((pathSetSuccSnocEquiv Φ N).symm (p, ψ)).1 f‖ ^ 2) =
        ∑' ψ : Φ, ‖stepPropagator ψ.1 (pathPropagator p.1 f)‖ ^ 2 := fun p ↦
    tsum_congr fun ψ ↦ by
      rw [pathSetSuccSnocEquiv_symm_val, pathPropagator_append, pathPropagator_singleton]
  have hhas := hasSum_equiv_prod_nonneg (pathSetSuccSnocEquiv Φ N).symm
    (g := fun q : pathSet Φ (N + 1) ↦ ‖pathPropagator q.1 f‖ ^ 2)
    (fun _ ↦ sq_nonneg _) hinner_summ (houter_summ.congr fun p ↦ (hinner_eq p).symm)
  rw [energyRemainder_def, hhas.tsum_eq]
  exact tsum_congr hinner_eq

/-- Square-summability of $(U[p]f)_{p \in P}$ for any subset $P \subseteq \Phi^N$ with
$\Phi \subseteq \mathfrak{F}$. -/
theorem memℓp_pathPropagator_of_subset {d : ℕ} (χ : FilterFun d) (Ψ : Set (FilterFun d))
    [IsScatteringFilterBank χ Ψ] {Φ : Set (FilterFun d)} (hΦ : Φ ⊆ insert χ Ψ)
    {P : Set (ScatPath d)} {N : ℕ} (hP : P ⊆ pathSet Φ N) (f : L2Signal d) :
    Memℓp (fun p : P ↦ pathPropagator p.1 f) 2 := by
  rw [memℓp_two_iff_summable_sq]
  exact ((summable_pathPropagator_sq χ Ψ hΦ N f).comp_injective
    (Set.inclusion_injective hP)).congr fun _ ↦ rfl

/-- Square-summability of $(U[p]f)_{p \in P}$ for any path subset $P \subseteq \Psi^N$. -/
theorem memℓp_pathPropagator {d : ℕ} (χ : FilterFun d) (Ψ : Set (FilterFun d))
    [IsScatteringFilterBank χ Ψ] {P : Set (ScatPath d)} {N : ℕ} (hP : P ⊆ pathSet Ψ N)
    (f : L2Signal d) :
    Memℓp (fun p : P ↦ pathPropagator p.1 f) 2 :=
  memℓp_pathPropagator_of_subset χ Ψ (subset_insert χ Ψ) hP f

/-- Square-summability of $(S[p; \chi]f)_{p \in P}$ for any path subset $P \subseteq \Psi^N$. -/
theorem memℓp_windowedPathPropagator_of_subset_pathSet {d : ℕ} (χ : FilterFun d)
    (Ψ : Set (FilterFun d)) [IsScatteringFilterBank χ Ψ] {P : Set (ScatPath d)} {N : ℕ}
    (hP : P ⊆ pathSet Ψ N) (f : L2Signal d) :
    Memℓp (fun p : P ↦ windowedPathPropagator p.1 χ f) 2 := by
  refine (memℓp_pathPropagator χ Ψ hP f).mono' fun p ↦ ?_
  rw [windowedPathPropagator_def]
  have hle := norm_convL2_le_sup (pathPropagator p.1 f) χ
    (norm_fourier_window_le_one χ Ψ) zero_le_one
  rwa [one_mul] at hle

/-- Squared $\ell^2$-norm of the full depth-$N$ propagator $U[\Phi^N]f$ equals the energy remainder
$W_N[\Phi](f)$. -/
theorem norm_sq_pathSetPropagator_eq_energyRemainder {d : ℕ} (χ : FilterFun d)
    (Ψ : Set (FilterFun d)) [IsScatteringFilterBank χ Ψ] {Φ : Set (FilterFun d)}
    (hΦ : Φ ⊆ insert χ Ψ) (N : ℕ) (f : L2Signal d) :
    ‖pathSetPropagator (pathSet Φ N) f (memℓp_pathPropagator_of_subset χ Ψ hΦ Subset.rfl f)‖ ^ 2 =
      energyRemainder Φ N f := by
  rw [norm_sq_lp2, energyRemainder_def]
  simp_rw [pathSetPropagator_apply]

private lemma energyRemainder_step_eq {d : ℕ} (χ : FilterFun d) (Ψ : Set (FilterFun d))
    [IsScatteringFilterBank χ Ψ] (n : ℕ) (f : L2Signal d) :
    ‖windowedPathSetPropagator (pathSet Ψ n) χ f
        (memℓp_windowedPathPropagator_of_subset_pathSet χ Ψ Subset.rfl f)‖ ^ 2 +
      energyRemainder Ψ (n + 1) f = energyRemainder Ψ n f := by
  rw [energyRemainder_succ_append χ Ψ (subset_insert χ Ψ) n f, norm_sq_lp2]
  have hinner : ∀ p : pathSet Ψ n,
      (∑' ψ : Ψ, ‖stepPropagator ψ.1 (pathPropagator p.1 f)‖ ^ 2) =
        ‖pathPropagator p.1 f‖ ^ 2 - ‖windowedPathPropagator p.1 χ f‖ ^ 2 := by
    intro p
    have hframe := (IsScatteringFilterBank.hasSum_filter_norm_sq (χ := χ) (Ψ := Ψ)
      (pathPropagator p.1 f)).tsum_eq
    rw [← windowedPathPropagator_def] at hframe
    exact (tsum_congr fun ψ ↦ by rw [stepPropagator_apply, norm_modulusL2]).trans hframe
  simp_rw [hinner, windowedPathSetPropagator_apply]
  have hs1 := memℓp_two_iff_summable_sq.mp (memℓp_pathPropagator χ Ψ (N := n) Subset.rfl f)
  have hs2 := memℓp_two_iff_summable_sq.mp
    (memℓp_windowedPathPropagator_of_subset_pathSet χ Ψ (N := n) Subset.rfl f)
  rw [hs1.tsum_sub hs2, ← energyRemainder_def]
  ring

/-- Layer-by-layer scattering energy decomposition
$\sum_{n=0}^{N-1} \|S[\Psi^n; \chi]f\|_{\ell^2}^2 + W_N[\Psi](f) = \|f\|_2^2$ for all
$N \in \mathbb{N}$ and $f \in L^2(\mathbb{R}^d)$. -/
theorem energy_decomposition {d : ℕ} (χ : FilterFun d) (Ψ : Set (FilterFun d))
    [IsScatteringFilterBank χ Ψ] (N : ℕ) (f : L2Signal d) :
    (∑ n ∈ Finset.range N,
      ‖windowedPathSetPropagator (pathSet Ψ n) χ f
        (memℓp_windowedPathPropagator_of_subset_pathSet χ Ψ Subset.rfl f)‖ ^ 2) +
      energyRemainder Ψ N f = ‖f‖ ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, add_assoc, energyRemainder_step_eq χ Ψ N f, ih]

/-- Monotonicity of the scattering energy remainder: $W_M[\Psi](f) \le W_N[\Psi](f)$ whenever
$N \le M$. -/
theorem antitone_energyRemainder {d : ℕ} (χ : FilterFun d) (Ψ : Set (FilterFun d))
    [IsScatteringFilterBank χ Ψ] (f : L2Signal d) :
    Antitone (fun N : ℕ ↦ energyRemainder Ψ N f) :=
  antitone_nat_of_succ_le fun n ↦ by
    linarith [energyRemainder_step_eq χ Ψ n f,
      sq_nonneg ‖windowedPathSetPropagator (pathSet Ψ n) χ f
        (memℓp_windowedPathPropagator_of_subset_pathSet χ Ψ Subset.rfl f)‖]

private lemma summable_windowedPathSetPropagator_sq {d : ℕ} (χ : FilterFun d)
    (Ψ : Set (FilterFun d)) [IsScatteringFilterBank χ Ψ] (f : L2Signal d) :
    Summable (fun n : ℕ ↦
      ‖windowedPathSetPropagator (pathSet Ψ n) χ f
        (memℓp_windowedPathPropagator_of_subset_pathSet χ Ψ Subset.rfl f)‖ ^ 2) :=
  summable_of_sum_range_le (c := ‖f‖ ^ 2) (fun _ ↦ sq_nonneg _) fun N ↦ by
    linarith [energy_decomposition χ Ψ N f, energyRemainder_nonneg Ψ N f]

private lemma hasSum_windowedPathPropagator_allPaths {d : ℕ} (χ : FilterFun d)
    (Ψ : Set (FilterFun d)) [IsScatteringFilterBank χ Ψ] (f : L2Signal d) :
    HasSum (fun p : allPaths Ψ ↦ ‖windowedPathPropagator p.1 χ f‖ ^ 2)
      (∑' n : ℕ, ‖windowedPathSetPropagator (pathSet Ψ n) χ f
        (memℓp_windowedPathPropagator_of_subset_pathSet χ Ψ Subset.rfl f)‖ ^ 2) := by
  have hlayer_summ := summable_windowedPathSetPropagator_sq χ Ψ f
  have hcongr : ∀ n : ℕ,
      ‖windowedPathSetPropagator (pathSet Ψ n) χ f
        (memℓp_windowedPathPropagator_of_subset_pathSet χ Ψ Subset.rfl f)‖ ^ 2 =
      ∑' q : pathSet Ψ n,
        ‖windowedPathPropagator ((allPathsEquivSigma Ψ).symm ⟨n, q⟩).1 χ f‖ ^ 2 := fun n ↦ by
    rw [norm_sq_lp2]
    exact tsum_congr fun q ↦ by rw [allPathsEquivSigma_symm_val, windowedPathSetPropagator_apply]
  have hhas := hasSum_equiv_sigma_nonneg (allPathsEquivSigma Ψ).symm
    (g := fun p : allPaths Ψ ↦ ‖windowedPathPropagator p.1 χ f‖ ^ 2)
    (fun _ ↦ sq_nonneg _)
    (fun n ↦ (memℓp_two_iff_summable_sq.mp
      (memℓp_windowedPathPropagator_of_subset_pathSet χ Ψ (N := n) Subset.rfl f)).congr
      fun q ↦ by rw [allPathsEquivSigma_symm_val])
    (hlayer_summ.congr hcongr)
  exact (tsum_congr fun n ↦ (hcongr n).symm) ▸ hhas

/-- Square-summability of $(S[p; \chi]f)_{p \in \mathcal{P}_\Psi}$ across all finite-length
scattering paths. -/
theorem memℓp_windowedPathPropagator_allPaths {d : ℕ} (χ : FilterFun d) (Ψ : Set (FilterFun d))
    [IsScatteringFilterBank χ Ψ] (f : L2Signal d) :
    Memℓp (fun p : allPaths Ψ ↦ windowedPathPropagator p.1 χ f) 2 :=
  memℓp_two_iff_summable_sq.mpr (hasSum_windowedPathPropagator_allPaths χ Ψ f).summable

/-- Windowed scattering transform
$\mathcal{S}[\mathfrak{F}] = S[\mathcal{P}_\Psi; \chi] : L^2(\mathbb{R}^d) \to
\ell^2(\mathcal{P}_\Psi; L^2(\mathbb{R}^d))$ associated with $\mathfrak{F} = \{\chi\} \cup \Psi$. -/
def scatteringTransform {d : ℕ} (χ : FilterFun d) (Ψ : Set (FilterFun d))
    [IsScatteringFilterBank χ Ψ] (f : L2Signal d) :
    lp (fun _ : allPaths Ψ ↦ L2Signal d) 2 :=
  windowedPathSetPropagator (allPaths Ψ) χ f (memℓp_windowedPathPropagator_allPaths χ Ψ f)

/-- Unapplied definitional unfolding of `scatteringTransform`. -/
theorem scatteringTransform_def {d : ℕ} (χ : FilterFun d) (Ψ : Set (FilterFun d))
    [IsScatteringFilterBank χ Ψ] (f : L2Signal d) :
    scatteringTransform χ Ψ f =
      windowedPathSetPropagator (allPaths Ψ) χ f
        (memℓp_windowedPathPropagator_allPaths χ Ψ f) := by
  rfl

/-- Evaluation of the windowed scattering transform at a finite path $p \in \mathcal{P}_\Psi$. -/
@[simp]
theorem scatteringTransform_apply {d : ℕ} (χ : FilterFun d) (Ψ : Set (FilterFun d))
    [IsScatteringFilterBank χ Ψ] (f : L2Signal d) (p : allPaths Ψ) :
    (scatteringTransform χ Ψ f : ∀ _ : allPaths Ψ, L2Signal d) p =
      windowedPathPropagator p.1 χ f := by
  rw [scatteringTransform_def, windowedPathSetPropagator_apply]

/-- Asymptotic limit
$\lim_{N \to \infty} W_N[\Psi](f) = \|f\|_2^2 - \|\mathcal{S}[\mathfrak{F}]f\|_{\ell^2}^2$ of the
scattering energy remainder. -/
theorem tendsto_energyRemainder {d : ℕ} (χ : FilterFun d) (Ψ : Set (FilterFun d))
    [IsScatteringFilterBank χ Ψ] (f : L2Signal d) :
    Tendsto (fun N : ℕ ↦ energyRemainder Ψ N f) atTop
      (𝓝 (‖f‖ ^ 2 - ‖scatteringTransform χ Ψ f‖ ^ 2)) := by
  have hnorm_S : ‖scatteringTransform χ Ψ f‖ ^ 2 =
      ∑' n : ℕ, ‖windowedPathSetPropagator (pathSet Ψ n) χ f
        (memℓp_windowedPathPropagator_of_subset_pathSet χ Ψ Subset.rfl f)‖ ^ 2 := by
    rw [norm_sq_lp2]
    simp_rw [scatteringTransform_apply]
    exact (hasSum_windowedPathPropagator_allPaths χ Ψ f).tsum_eq
  have htend := (tendsto_const_nhds (x := ‖f‖ ^ 2)).sub
    (summable_windowedPathSetPropagator_sq χ Ψ f).hasSum.tendsto_sum_nat
  rw [← hnorm_S] at htend
  exact htend.congr fun N ↦ by linarith [energy_decomposition χ Ψ N f]

/-- Norm bound $\|\mathcal{S}[\mathfrak{F}]f\|_{\ell^2} \le \|f\|_2$ for the windowed scattering
transform. -/
theorem norm_scatteringTransform_le {d : ℕ} (χ : FilterFun d) (Ψ : Set (FilterFun d))
    [IsScatteringFilterBank χ Ψ] (f : L2Signal d) :
    ‖scatteringTransform χ Ψ f‖ ≤ ‖f‖ := by
  have hnn : 0 ≤ ‖f‖ ^ 2 - ‖scatteringTransform χ Ψ f‖ ^ 2 :=
    ge_of_tendsto' (tendsto_energyRemainder χ Ψ f) fun N ↦ energyRemainder_nonneg Ψ N f
  exact le_of_sq_le_sq (by linarith) (norm_nonneg f)

/-- Equivalence between asymptotic energy decay $\lim_{N \to \infty} W_N[\Psi](f) = 0$ and energy
conservation $\|\mathcal{S}[\mathfrak{F}]f\|_{\ell^2}^2 = \|f\|_2^2$. -/
theorem tendsto_energyRemainder_zero_iff_norm_scatteringTransform_eq {d : ℕ} (χ : FilterFun d)
    (Ψ : Set (FilterFun d)) [IsScatteringFilterBank χ Ψ] (f : L2Signal d) :
    Tendsto (fun N : ℕ ↦ energyRemainder Ψ N f) atTop (𝓝 0) ↔
      ‖scatteringTransform χ Ψ f‖ ^ 2 = ‖f‖ ^ 2 := by
  have htend := tendsto_energyRemainder χ Ψ f
  exact ⟨fun h0 ↦ by linarith [tendsto_nhds_unique htend h0], fun heq ↦ by simpa [heq] using htend⟩

/-- Non-triviality of windowed modulus features under a low-pass condition: if
$g, \chi \in L^1(\mathbb{R}^d) \cap L^2(\mathbb{R}^d)$ satisfy $g \ne 0$ and
$\widehat{\chi}(0) \ne 0$, then $|g| * \chi \ne 0$. -/
theorem windowed_modulus_ne_zero_of_fourier_zero_ne_zero {d : ℕ} {g χ : FilterFun d}
    (hg : g.1 ≠ 0) (hχ : 𝓕 (⇑χ.1) 0 ≠ 0) :
    convL2 (modulusL2 g.1) χ ≠ 0 := by
  let mg : FilterFun d :=
    ⟨modulusL2 g.1, (Complex.ofRealCLM.integrable_comp g.2.norm).congr (coeFn_modulusL2 g.1).symm⟩
  have hmg0 : 𝓕 (⇑mg.1) 0 ≠ 0 := by
    rw [fourier_congr_ae (coeFn_modulusL2 g.1) 0, Real.fourier_eq]
    have h0eq : (∫ v : Eucl d, 𝐞 (-⟪v, (0 : Eucl d)⟫_ℝ) • ((‖g.1 v‖ : ℝ) : ℂ)) =
        ∫ v : Eucl d, ((‖g.1 v‖ : ℝ) : ℂ) :=
      integral_congr_ae (Eventually.of_forall fun v ↦ by simp)
    rw [h0eq, integral_complex_ofReal, Complex.ofReal_ne_zero]
    intro hint0
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ norm_nonneg _) g.2.norm).mp hint0
    refine hg (Lp.ext_iff.mpr ?_)
    filter_upwards [hae0, Lp.coeFn_zero ℂ 2 (volume : Measure (Eucl d))] with x hx h0
    rw [h0, Pi.zero_apply]
    exact norm_eq_zero.mp hx
  let φ : Eucl d → ℝ := fun ξ ↦ ‖𝓕 (⇑mg.1) ξ‖ * ‖𝓕 (⇑χ.1) ξ‖
  have hcont : Continuous φ :=
    (continuous_fourier_filter mg).norm.mul (continuous_fourier_filter χ).norm
  have hφ0 : 0 < φ 0 := mul_pos (norm_pos_iff.mpr hmg0) (norm_pos_iff.mpr hχ)
  let U : Set (Eucl d) := {ξ : Eucl d | φ 0 / 2 < φ ξ} ∩ Metric.ball 0 1
  have hU_open : IsOpen U := (isOpen_lt continuous_const hcont).inter Metric.isOpen_ball
  have hU_pos : volume U ≠ 0 :=
    hU_open.measure_ne_zero volume ⟨0, half_lt_self hφ0, Metric.mem_ball_self zero_lt_one⟩
  have hU_lt : volume U < ⊤ := (measure_mono inter_subset_right).trans_lt measure_ball_lt_top
  have hae_Fmg : (𝓕 mg.1 : L2Signal d) =ᵐ[volume] 𝓕 (⇑mg.1) :=
    fourier_L2_ae_eq_fourier_L1 mg.1 mg.2
  have hae_φ : (fun ξ : Eucl d ↦ ‖(𝓕 mg.1 : L2Signal d) ξ‖ ^ 2 * ‖𝓕 (⇑χ.1) ξ‖ ^ 2) =ᵐ[volume]
      fun ξ ↦ φ ξ ^ 2 :=
    hae_Fmg.mono fun ξ hξ ↦ by simp [φ, hξ, mul_pow]
  have hint_φ : Integrable (fun ξ : Eucl d ↦ φ ξ ^ 2) volume :=
    (integrable_fourier_sq_mul_filter_sq mg.1 χ).congr hae_φ
  have hsq_pos : 0 < ‖convL2 (modulusL2 g.1) χ‖ ^ 2 := by
    change 0 < ‖convL2 mg.1 χ‖ ^ 2
    rw [norm_convL2_sq, integral_congr_ae hae_φ]
    have h1 : ∫ _ in U, (φ 0 / 2) ^ 2 ≤ ∫ ξ in U, φ ξ ^ 2 :=
      setIntegral_mono_on (integrableOn_const hU_lt.ne) hint_φ.integrableOn hU_open.measurableSet
        fun ξ hξ ↦ pow_le_pow_left₀ (half_pos hφ0).le hξ.1.le 2
    have h2 : ∫ ξ in U, φ ξ ^ 2 ≤ ∫ ξ, φ ξ ^ 2 :=
      setIntegral_le_integral hint_φ (Eventually.of_forall fun _ ↦ sq_nonneg _)
    rw [setIntegral_const, smul_eq_mul] at h1
    exact (mul_pos (ENNReal.toReal_pos hU_pos hU_lt.ne) (pow_pos (half_pos hφ0) 2)).trans_le
      (h1.trans h2)
  intro hzero
  rw [hzero, norm_zero, zero_pow two_ne_zero] at hsq_pos
  exact lt_irrefl 0 hsq_pos

end Papers.arxiv_2406_05121
