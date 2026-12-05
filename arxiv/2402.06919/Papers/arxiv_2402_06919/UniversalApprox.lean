module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Luxembourg, Dor Tsur, Haim Permuter,
   "TREET: TRansfer Entropy Estimation via Transformers", arXiv:2402.06919 (v1),
   https://arxiv.org/abs/2402.06919. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_06919.Architecture
import Mathlib.Topology.TietzeExtension

/-!
# Universal Approximation for Standard and Causal Transformers

Formalizes the compact-domain universal approximation theorems for sequence-to-sequence
transformers (`transformerClass`), causally masked transformers (`causalTransformerClass`), and
scalar causal TREET transformers (`causalScalarTransformerClass`,
`boundedCausalScalarTransformerClass`) under standard Lean axioms, built on
`Real.exists_reluRidgeNet_euclidean_abs_sub_lt_of_isCompact`.

## Main declarations
* Sequence $\ell_1$ distance: `seqL1Dist`, `seqL1Dist_self`, `seqL1Dist_comm`, `seqL1Dist_nonneg`,
  `seqL1Dist_triangle`, `abs_sub_le_seqL1Dist`, `seqL1Dist_lt_of_abs_sub_lt`.
* Tietze extensions on compact sequence sets: `prefixZeroMask`,
  `exists_continuous_eqOn_of_isCompact`, `exists_continuous_isCausalSeqMap_eqOn_of_isCompact`.
* Standard & causal transformer universal approximation: `universal_approx_transformers_sup`,
  `universal_approx_transformers`, `universal_approx_transformers_union`,
  `universal_approx_transformers_open_codomain`, `universal_approx_causal_transformers_sup`,
  `universal_approx_causal_transformers`, `universal_approx_causal_transformers_open_codomain`.
* Final-time causal readout & scalar TREET universal approximation: `causalSoftmaxWeight_last`,
  `TransformerBlock.causalEval_last_eq_eval_last`, `boundedCausalScalarTransformerClass_mono`,
  `universal_approx_causalScalarTransformers`, `universal_approx_boundedCausalScalarTransformers`.

## Source correspondence
* `arXiv:2402.06919v1`: Section II-D, Appendix B.3
  (`Approximation` subsection). Uniform approximation by continuous single-block transformers holds
  on compact input sets `K` (and preserves open target codomains `Z` when `MapsTo f K Z`).
-/

@[expose] public section

namespace Papers.arxiv_2402_06919
open Real Set
open scoped BigOperators Topology

private lemma contSum {α ι : Type*} [TopologicalSpace α] [Fintype ι] {f : ι → α → ℝ}
    (hf : ∀ i, Continuous (f i)) : Continuous fun a ↦ ∑ i, f i a := by
  classical
  have h : ∀ s : Finset ι, (∀ i ∈ s, Continuous (f i)) → Continuous fun a ↦ ∑ i ∈ s, f i a := by
    intro s; induction s using Finset.induction_on with
    | empty => intro _; simpa using continuous_const
    | insert i s hi ih =>
      intro hs; simp_rw [Finset.sum_insert hi]
      exact (hs i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj))
  exact h Finset.univ fun i _ ↦ hf i

/-! ### Sequence $\ell_1$ Distance -/

section SeqL1Dist
variable {d_o l : ℕ}
/-- Entrywise $\ell_1$ distance $\sum_{o, t} |A_{o, t} - B_{o, t}|$ on
$\mathbb{R}^{d_o \times l}$. -/
def seqL1Dist (A B : Fin d_o → Fin l → ℝ) : ℝ := ∑ o, ∑ t, |A o t - B o t|
theorem seqL1Dist_def (A B : Fin d_o → Fin l → ℝ) :
    seqL1Dist A B = ∑ o, ∑ t, |A o t - B o t| := rfl
@[simp, grind =] theorem seqL1Dist_self (A : Fin d_o → Fin l → ℝ) : seqL1Dist A A = 0 := by
  simp [seqL1Dist]
/-- Symmetry of `seqL1Dist`. -/
theorem seqL1Dist_comm (A B : Fin d_o → Fin l → ℝ) : seqL1Dist A B = seqL1Dist B A := by
  simp only [seqL1Dist_def, abs_sub_comm]
/-- Nonnegativity of `seqL1Dist`. -/
theorem seqL1Dist_nonneg (A B : Fin d_o → Fin l → ℝ) : 0 ≤ seqL1Dist A B :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
/-- Triangle inequality for `seqL1Dist`. -/
theorem seqL1Dist_triangle (A B C : Fin d_o → Fin l → ℝ) :
    seqL1Dist A C ≤ seqL1Dist A B + seqL1Dist B C := by
  simp only [seqL1Dist_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun o _ ↦ Finset.sum_le_sum fun t _ ↦ abs_sub_le (A o t) (B o t) (C o t)
/-- Every entrywise difference is bounded by `seqL1Dist`. -/
theorem abs_sub_le_seqL1Dist (A B : Fin d_o → Fin l → ℝ) (o : Fin d_o) (t : Fin l) :
    |A o t - B o t| ≤ seqL1Dist A B :=
  (Finset.single_le_sum (fun t' _ ↦ abs_nonneg (A o t' - B o t')) (Finset.mem_univ t)).trans <|
    Finset.single_le_sum (fun o' _ ↦ Finset.sum_nonneg fun t' _ ↦ abs_nonneg (A o' t' - B o' t'))
      (Finset.mem_univ o)
/-- Upper bound on `seqL1Dist` from a uniform entrywise bound `δ`. -/
theorem seqL1Dist_le_mul_of_abs_sub_le {A B : Fin d_o → Fin l → ℝ} {δ : ℝ}
    (h : ∀ o t, |A o t - B o t| ≤ δ) : seqL1Dist A B ≤ (d_o : ℝ) * (l : ℝ) * δ :=
  (Finset.sum_le_sum fun o _ ↦ Finset.sum_le_sum fun t _ ↦ h o t).trans_eq (by simp [mul_assoc])
/-- Strict bound `seqL1Dist A B < ε` from entrywise error `< ε / (d_o * l + 1)`. -/
theorem seqL1Dist_lt_of_abs_sub_lt {A B : Fin d_o → Fin l → ℝ} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ o t, |A o t - B o t| < ε / ((d_o : ℝ) * (l : ℝ) + 1)) : seqL1Dist A B < ε := by
  have hden : 0 < (d_o : ℝ) * (l : ℝ) + 1 := by positivity
  have hlt : (d_o : ℝ) * (l : ℝ) * (ε / ((d_o : ℝ) * (l : ℝ) + 1)) <
      ((d_o : ℝ) * (l : ℝ) + 1) * (ε / ((d_o : ℝ) * (l : ℝ) + 1)) := by
    nlinarith [div_pos hε hden]
  rw [mul_div_cancel₀ ε hden.ne'] at hlt
  exact (seqL1Dist_le_mul_of_abs_sub_le fun o t ↦ (h o t).le).trans_lt hlt
end SeqL1Dist

/-! ### Continuous and Causal Tietze Extensions on Compact Sets -/

section CausalExtension
variable {d_i d_o l : ℕ}
/-- Prefix zero-masking operator setting future coordinates $j > t$ to $0$. -/
def prefixZeroMask (t : Fin l) (X : Fin d_i → Fin l → ℝ) : Fin d_i → Fin l → ℝ :=
  fun k j ↦ if j ≤ t then X k j else 0
theorem prefixZeroMask_def (t : Fin l) (X : Fin d_i → Fin l → ℝ) :
    prefixZeroMask t X = fun k j ↦ if j ≤ t then X k j else 0 := rfl
/-- `prefixZeroMask t` is continuous on `Fin d_i → Fin l → ℝ`. -/
@[fun_prop] theorem continuous_prefixZeroMask (t : Fin l) :
    Continuous (prefixZeroMask (d_i := d_i) t) := by
  refine continuous_pi fun k ↦ continuous_pi fun j ↦ ?_
  by_cases h : j ≤ t
  · simp only [prefixZeroMask, ite_eq_left_iff.mpr fun h' ↦ absurd h h']
    exact (continuous_apply j).comp (continuous_apply k)
  · simp only [prefixZeroMask, ite_eq_right_iff.mpr fun h' ↦ absurd h' h]; exact continuous_const
/-- A causal sequence map at time `t` depends only on `prefixZeroMask t X`. -/
theorem IsCausalSeqMap.apply_prefixZeroMask {F : (Fin d_i → Fin l → ℝ) → (Fin d_o → Fin l → ℝ)}
    (hF : IsCausalSeqMap F) (X : Fin d_i → Fin l → ℝ) (o : Fin d_o) (t : Fin l) :
    F (prefixZeroMask t X) o t = F X o t :=
  hF (prefixZeroMask t X) X t (fun _ _ hs ↦ ite_eq_left_iff.mpr fun h' ↦ absurd hs h') o
/-- Continuous Tietze extension of a map continuous on a compact set `K` to all sequences. -/
theorem exists_continuous_eqOn_of_isCompact {K : Set (Fin d_i → Fin l → ℝ)} (hK : IsCompact K)
    {f : (Fin d_i → Fin l → ℝ) → (Fin d_o → Fin l → ℝ)} (hf : ContinuousOn f K) :
    ∃ F : (Fin d_i → Fin l → ℝ) → (Fin d_o → Fin l → ℝ), Continuous F ∧ EqOn F f K := by
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hK.isClosed
    ⟨fun u : K ↦ f u.1, hf.comp_continuous continuous_subtype_val Subtype.prop⟩
  exact ⟨g, g.continuous, fun u hu ↦ congrArg (· ⟨u, hu⟩) (congrArg DFunLike.coe hg)⟩
/-- Continuous causal Tietze extension: every causal map continuous on a compact set `K` extends
to a globally continuous causal map agreeing with `f` on `K`. -/
theorem exists_continuous_isCausalSeqMap_eqOn_of_isCompact {K : Set (Fin d_i → Fin l → ℝ)}
    (hK : IsCompact K) {f : (Fin d_i → Fin l → ℝ) → (Fin d_o → Fin l → ℝ)}
    (hcausal : IsCausalSeqMap f) (hf : ContinuousOn f K) :
    ∃ F : (Fin d_i → Fin l → ℝ) → (Fin d_o → Fin l → ℝ),
      Continuous F ∧ IsCausalSeqMap F ∧ EqOn F f K := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hfK : Continuous fun u : K ↦ f u.1 :=
    hf.comp_continuous continuous_subtype_val Subtype.prop
  have hex : ∀ (o : Fin d_o) (t : Fin l), ∃ H : C(Fin d_i → {j : Fin l // j ≤ t} → ℝ, ℝ),
      ∀ u ∈ K, H (fun k j ↦ u k j.1) = f u o t := fun o t ↦ by
    let p : K → (Fin d_i → {j : Fin l // j ≤ t} → ℝ) := fun u k j ↦ u.1 k j.1
    have hp : Continuous p := continuous_pi fun k ↦ continuous_pi fun j ↦
      (continuous_apply j.1).comp ((continuous_apply k).comp continuous_subtype_val)
    let q : K → range p := rangeFactorization p
    have hq_cont : Continuous q := hp.rangeFactorization
    have hq_cl : IsClosedMap q := fun C hC ↦ (hC.isCompact.image hq_cont).isClosed
    have hq_quot : Topology.IsQuotientMap q :=
      hq_cl.isQuotientMap hq_cont fun y ↦ ⟨y.2.choose, Subtype.ext y.2.choose_spec⟩
    let h : range p → ℝ := fun y ↦ f (y.2.choose : K).1 o t
    have hcomp : h ∘ q = fun u : K ↦ f u.1 o t := by
      ext u; have hu : p (q u).2.choose = p u := (q u).2.choose_spec
      exact hcausal _ _ t (fun k s hs ↦ congrFun (congrFun hu k) ⟨s, hs⟩) o
    have hh_cont : Continuous h := hq_quot.continuous_iff.mpr <| hcomp.symm ▸
      ((continuous_apply t).comp ((continuous_apply o).comp hfK))
    obtain ⟨H, hH⟩ := ContinuousMap.exists_restrict_eq (isCompact_range hp).isClosed ⟨h, hh_cont⟩
    exact ⟨H, fun u hu ↦ (congrArg (fun φ : C(range p, ℝ) ↦ φ (q ⟨u, hu⟩)) hH).trans
      (congrFun hcomp ⟨u, hu⟩)⟩
  choose H hH using hex
  refine ⟨fun u o t ↦ H o t (fun k j ↦ u k j.1),
    continuous_pi fun o ↦ continuous_pi fun t ↦ (H o t).continuous.comp <|
      continuous_pi fun k ↦ continuous_pi fun j ↦ (continuous_apply j.1).comp (continuous_apply k),
    fun U U' t₀ hU o ↦ congrArg (H o t₀) (by ext k ⟨j, hj⟩; exact hU k j hj),
    fun u hu ↦ by ext o t; exact hH o t u hu⟩
end CausalExtension

/-! ### Finite-Coordinate ReLU Networks and Single-Block Transformer Construction -/

private def finReluNet {d N : ℕ} (c : Fin N → ℝ) (w : Fin N → Fin d → ℝ) (b : Fin N → ℝ)
    (bias : ℝ) (z : Fin d → ℝ) : ℝ :=
  bias + ∑ r : Fin N, c r * Real.relu ((∑ e : Fin d, w r e * z e) + b r)

private lemma abs_finReluNet_sub_le {d N : ℕ} (c : Fin N → ℝ) (w : Fin N → Fin d → ℝ)
    (b : Fin N → ℝ) (bias : ℝ) {z z' : Fin d → ℝ} {δ : ℝ} (hz : ∀ e, |z e - z' e| ≤ δ) :
    |finReluNet c w b bias z - finReluNet c w b bias z'| ≤
      (∑ r : Fin N, |c r| * ∑ e : Fin d, |w r e|) * δ := by
  have hsub : finReluNet c w b bias z - finReluNet c w b bias z' = ∑ r : Fin N, c r *
      (Real.relu ((∑ e, w r e * z e) + b r) - Real.relu ((∑ e, w r e * z' e) + b r)) := by
    simp only [finReluNet, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, mul_sub]
  rw [hsub, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
  rw [abs_mul, mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h1 := Real.abs_relu_sub_relu_le ((∑ e, w r e * z e) + b r) ((∑ e, w r e * z' e) + b r)
  have h2 : ((∑ e, w r e * z e) + b r) - ((∑ e, w r e * z' e) + b r) =
      ∑ e, w r e * (z e - z' e) := by
    simp only [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, mul_sub]
  rw [h2] at h1; refine h1.trans ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
  rw [Finset.sum_mul]; exact Finset.sum_le_sum fun e _ ↦ by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hz e) (abs_nonneg _)

private lemma exists_finReluNet_abs_sub_lt_of_isCompact {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK : IsCompact K) {Φ : (Fin d → ℝ) → ℝ} (hΦ : ContinuousOn Φ K) {η : ℝ} (hη : 0 < η) :
    ∃ (N : ℕ) (c : Fin N → ℝ) (w : Fin N → Fin d → ℝ) (b : Fin N → ℝ) (bias : ℝ),
      ∀ z ∈ K, |Φ z - finReluNet c w b bias z| < η := by
  let eqv := EuclideanSpace.equiv (Fin d) ℝ
  have hΦe : ContinuousOn (Φ ∘ eqv) (eqv.symm '' K) :=
    hΦ.comp eqv.continuous.continuousOn fun _ ⟨z, hz, hze⟩ ↦ hze ▸ by simpa using hz
  obtain ⟨N, c, wE, b, bias, happrox⟩ :=
    Real.exists_reluRidgeNet_euclidean_abs_sub_lt_of_isCompact
      (hK.image eqv.symm.continuous) hΦe hη
  refine ⟨N, c, fun r e ↦ (wE r).ofLp e, b, bias, fun z hz ↦ ?_⟩
  have heq : Real.reluRidgeNet c wE b bias (eqv.symm z) =
      finReluNet c (fun r e ↦ (wE r).ofLp e) b bias z := by
    simp only [Real.reluRidgeNet_def, finReluNet]; congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 3; rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    change z e * star ((wE r).ofLp e) = (wE r).ofLp e * z e; simp [mul_comm]
  simpa [Function.comp_apply, heq] using happrox (eqv.symm z) ⟨z, hz, rfl⟩

private lemma exists_seq_entry_bound_of_isCompact {d_i l : ℕ}
    {K : Set (Fin d_i → Fin l → ℝ)} (hK : IsCompact K) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ u ∈ K, ∀ k j, |u k j| ≤ R := by
  let φ : (Fin d_i → Fin l → ℝ) → ℝ := fun u ↦ ∑ k, ∑ j, |u k j|
  have hφ : Continuous φ := contSum fun k ↦ contSum fun j ↦
    continuous_abs.comp ((continuous_apply j).comp (continuous_apply k))
  obtain ⟨M_X, hMX⟩ := (hK.image hφ).bddAbove
  refine ⟨max M_X 1, le_max_right _ _, fun u hu k j ↦
    ((Finset.single_le_sum (fun j' _ ↦ abs_nonneg (u k j')) (Finset.mem_univ j)).trans <|
      Finset.single_le_sum (fun k' _ ↦ Finset.sum_nonneg fun j' _ ↦ abs_nonneg (u k' j'))
        (Finset.mem_univ k)).trans ((hMX ⟨u, hu, rfl⟩).trans (le_max_left _ _))⟩

private lemma exists_stacked_relu_and_scale {d_e d_o l : ℕ} {R : ℝ} (hR1 : 1 ≤ R)
    {Φ : Fin d_o → (Fin d_e → ℝ) → ℝ} (hΦ : ∀ o, Continuous (Φ o)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (c : Fin d_o → Fin M → ℝ) (w : Fin d_o → Fin M → Fin d_e → ℝ)
      (b : Fin d_o → Fin M → ℝ) (bias : Fin d_o → ℝ) (δ S : ℝ),
      0 < δ ∧ 2 * R * (l : ℝ) * Real.exp (-S) ≤ δ ∧
      ∀ (o : Fin d_o) (zIdeal zAct : Fin d_e → ℝ),
        (∀ e, |zIdeal e| ≤ R) → (∀ e, |zAct e - zIdeal e| ≤ δ) →
        |Φ o zIdeal - finReluNet (c o) (w o) (b o) (bias o) zAct| < ε := by
  have hR0 : 0 ≤ R := zero_le_one.trans hR1
  have hCube : IsCompact (Set.pi Set.univ fun _ : Fin d_e ↦ Set.Icc (-R) R) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hε2 : 0 < ε / 2 := half_pos hε
  choose N c₀ w₀ b₀ bias hNet using fun o : Fin d_o ↦
    exists_finReluNet_abs_sub_lt_of_isCompact hCube (hΦ o).continuousOn hε2
  let M := Finset.univ.sup N
  let c (o : Fin d_o) (m : Fin M) : ℝ := if hm : m.1 < N o then c₀ o ⟨m.1, hm⟩ else 0
  let w (o : Fin d_o) (m : Fin M) (e : Fin d_e) : ℝ :=
    if hm : m.1 < N o then w₀ o ⟨m.1, hm⟩ e else 0
  let b (o : Fin d_o) (m : Fin M) : ℝ := if hm : m.1 < N o then b₀ o ⟨m.1, hm⟩ else 0
  have hpad : ∀ o z, finReluNet (c o) (w o) (b o) (bias o) z =
      finReluNet (c₀ o) (w₀ o) (b₀ o) (bias o) z := fun o z ↦ by
    simp only [finReluNet]; congr 1
    have hNle : N o ≤ M := Finset.le_sup (Finset.mem_univ o)
    let emb : Fin (N o) ↪ Fin M := ⟨Fin.castLE hNle, Fin.castLE_injective hNle⟩
    rw [← Finset.sum_subset (s₁ := Finset.univ.map emb) (Finset.subset_univ _)]
    · rw [Finset.sum_map]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [emb, Function.Embedding.coeFn_mk, Fin.val_castLE, c, w, b, i.2, ↓reduceDIte,
        Fin.eta]
    · intro m _ hm
      have hmn : ¬ m.1 < N o := fun hlt ↦ hm <| Finset.mem_map.mpr
        ⟨⟨m.1, hlt⟩, Finset.mem_univ _, by ext; rfl⟩
      simp [c, hmn]
  let L_o (o : Fin d_o) : ℝ := ∑ m : Fin M, |c o m| * ∑ e : Fin d_e, |w o m e|
  let L_max : ℝ := ∑ o : Fin d_o, L_o o
  have hL0 : ∀ o, 0 ≤ L_o o := fun _ ↦ Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hLmax_pos : 0 < L_max + 1 := by
    linarith [Finset.sum_nonneg (s := Finset.univ) fun o _ ↦ hL0 o]
  let δ : ℝ := (ε / 2) / (L_max + 1); have hδ_pos : 0 < δ := div_pos hε2 hLmax_pos
  let S : ℝ := max 0 (Real.log ((2 * R * (l : ℝ) + 1) / δ))
  have hexpS : 2 * R * (l : ℝ) * Real.exp (-S) ≤ δ := by
    have hnum_pos : 0 < 2 * R * (l : ℝ) + 1 := by positivity
    have hexp : Real.exp (-S) ≤ δ / (2 * R * (l : ℝ) + 1) :=
      calc Real.exp (-S) ≤ Real.exp (-Real.log ((2 * R * (l : ℝ) + 1) / δ)) :=
            Real.exp_le_exp.mpr (neg_le_neg (le_max_right _ _))
        _ = δ / (2 * R * (l : ℝ) + 1) := by
            rw [Real.exp_neg, Real.exp_log (div_pos hnum_pos hδ_pos), inv_div]
    calc 2 * R * (l : ℝ) * Real.exp (-S)
        ≤ 2 * R * (l : ℝ) * (δ / (2 * R * (l : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ ≤ (2 * R * (l : ℝ) + 1) * (δ / (2 * R * (l : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) (div_pos hδ_pos hnum_pos).le
      _ = δ := mul_div_cancel₀ δ hnum_pos.ne'
  refine ⟨M, c, w, b, bias, δ, S, hδ_pos, hexpS, fun o zIdeal zAct hzCube hAz ↦ ?_⟩
  have herr1 : |Φ o zIdeal - finReluNet (c o) (w o) (b o) (bias o) zIdeal| < ε / 2 := by
    rw [hpad o zIdeal]; exact hNet o zIdeal fun e _ ↦ abs_le.mp (hzCube e)
  have herr2 : |finReluNet (c o) (w o) (b o) (bias o) zIdeal -
      finReluNet (c o) (w o) (b o) (bias o) zAct| < ε / 2 := by
    rw [abs_sub_comm]
    have hle : L_o o ≤ L_max := Finset.single_le_sum (fun o' _ ↦ hL0 o') (Finset.mem_univ o)
    have hlt : L_o o * δ < ε / 2 :=
      calc L_o o * δ ≤ L_max * ((ε / 2) / (L_max + 1)) := mul_le_mul_of_nonneg_right hle hδ_pos.le
        _ < (L_max + 1) * ((ε / 2) / (L_max + 1)) := by nlinarith [hδ_pos]
        _ = ε / 2 := mul_div_cancel₀ (ε / 2) hLmax_pos.ne'
    exact (abs_finReluNet_sub_le (c o) (w o) (b o) (bias o) hAz).trans_lt hlt
  linarith [abs_sub_le (Φ o zIdeal) (finReluNet (c o) (w o) (b o) (bias o) zIdeal)
    (finReluNet (c o) (w o) (b o) (bias o) zAct)]

private abbrev EmbDim (d_i d_o l : ℕ) : ℕ := d_i + (l + (l * d_i + d_o))
private abbrev EmbSum (d_i d_o l : ℕ) : Type := Fin d_i ⊕ Fin l ⊕ (Fin l × Fin d_i) ⊕ Fin d_o
private def embEquiv (d_i d_o l : ℕ) : EmbSum d_i d_o l ≃ Fin (EmbDim d_i d_o l) :=
  (Equiv.sumCongr (Equiv.refl _) <| Equiv.sumCongr (Equiv.refl _) <|
    Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans <|
    (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv)).trans <|
    (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv
private def headEquiv (d_i : ℕ) : Fin 1 ⊕ Fin d_i ≃ Fin (1 + d_i) := finSumFinEquiv

private def posHat {d_i d_o l : ℕ} (s : Fin l) (z : Fin (EmbDim d_i d_o l) → ℝ) : ℝ :=
  Real.relu (1 - |z (embEquiv d_i d_o l (.inr (.inl s))) - 1|)
private lemma continuous_posHat {d_i d_o l : ℕ} (s : Fin l) :
    Continuous (posHat (d_i := d_i) (d_o := d_o) s) :=
  Real.continuous_relu.comp <| continuous_const.sub <|
    continuous_abs.comp ((continuous_apply _).sub continuous_const)
private lemma posHat_eq_ite {d_i d_o l : ℕ} {z : Fin (EmbDim d_i d_o l) → ℝ} {t : Fin l}
    (hz : ∀ s', z (embEquiv d_i d_o l (.inr (.inl s'))) = if s' = t then 1 else 0) (s : Fin l) :
    posHat s z = if s = t then 1 else 0 := by
  simp only [posHat, hz s]; split_ifs <;> simp [relu_def]

private def approxBlockParams {d_i d_o l M : ℕ} (S : ℝ) (c : Fin d_o → Fin M → ℝ)
    (w : Fin d_o → Fin M → Fin (EmbDim d_i d_o l) → ℝ) (b : Fin d_o → Fin M → ℝ)
    (bias : Fin d_o → ℝ) :
    TransformerBlock d_i d_o l (EmbDim d_i d_o l) l (1 + d_i) (d_o * M) where
  w1 e k' := match (embEquiv d_i d_o l).symm e with
    | .inl k => if k = k' then 1 else 0
    | .inr _ => 0
  posEnc e t := match (embEquiv d_i d_o l).symm e with
    | .inr (.inl s) => if s = t then 1 else 0
    | _ => 0
  wO i e m := match (embEquiv d_i d_o l).symm e, (headEquiv d_i).symm m with
    | .inr (.inr (.inl (i', k))), .inr k' => if i = i' ∧ k = k' then 1 else 0
    | _, _ => 0
  wQ _ m e := match (headEquiv d_i).symm m, (embEquiv d_i d_o l).symm e with
    | .inl 0, .inr (.inl _) => S
    | _, _ => 0
  wK i m e := match (headEquiv d_i).symm m, (embEquiv d_i d_o l).symm e with
    | .inl 0, .inr (.inl s) => if s = i then 1 else 0
    | _, _ => 0
  wV _ m e := match (headEquiv d_i).symm m, (embEquiv d_i d_o l).symm e with
    | .inr k, .inl k' => if k = k' then 1 else 0
    | _, _ => 0
  w2 r e := w (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2 e
  w3 e r := match (embEquiv d_i d_o l).symm e with
    | .inr (.inr (.inr o)) =>
      let om := finProdFinEquiv.symm r; if o = om.1 then c om.1 om.2 else 0
    | _ => 0
  b1 r := b (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2
  b2 _ := 0
  wOut o e := match (embEquiv d_i d_o l).symm e with
    | .inr (.inr (.inr o')) => if o = o' then 1 else 0
    | _ => 0
  bOut := bias

private lemma approxBlock_posEncoded {d_i d_o l M : ℕ} (S : ℝ) (c : Fin d_o → Fin M → ℝ)
    (w : Fin d_o → Fin M → Fin (EmbDim d_i d_o l) → ℝ)
    (b : Fin d_o → Fin M → ℝ) (bias : Fin d_o → ℝ) (X : Fin d_i → Fin l → ℝ)
    (x : EmbSum d_i d_o l) (t : Fin l) :
    (approxBlockParams S c w b bias).posEncoded X (embEquiv d_i d_o l x) t =
      match x with
      | .inl k => X k t
      | .inr (.inl s) => if s = t then 1 else 0
      | _ => 0 := by
  rw [TransformerBlock.posEncoded_def]
  rcases x with k | s | ⟨j, k⟩ | o <;> simp [approxBlockParams]

private lemma approxBlock_headScore {d_i d_o l M : ℕ} (S : ℝ) (c : Fin d_o → Fin M → ℝ)
    (w : Fin d_o → Fin M → Fin (EmbDim d_i d_o l) → ℝ)
    (b : Fin d_o → Fin M → ℝ) (bias : Fin d_o → ℝ) (X : Fin d_i → Fin l → ℝ)
    (i j t : Fin l) :
    (approxBlockParams S c w b bias).headScore
      ((approxBlockParams S c w b bias).posEncoded X) i j t = if j = i then S else 0 := by
  rw [TransformerBlock.headScore_def, dotProduct, ← (headEquiv d_i).sum_comp]
  rw [Fintype.sum_sum_type, Fin.sum_univ_one]
  have hval : ∀ k : Fin d_i, (approxBlockParams S c w b bias).headKey
      ((approxBlockParams S c w b bias).posEncoded X) i j (headEquiv d_i (.inr k)) = 0 := fun k ↦ by
    rw [TransformerBlock.headKey_def, ← (embEquiv d_i d_o l).sum_comp]; simp [approxBlockParams]
  simp only [hval, zero_mul, Finset.sum_const_zero, add_zero]
  have hk0 : (approxBlockParams S c w b bias).headKey
      ((approxBlockParams S c w b bias).posEncoded X) i j (headEquiv d_i (.inl 0)) =
      if j = i then 1 else 0 := by
    rw [TransformerBlock.headKey_def, ← (embEquiv d_i d_o l).sum_comp]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [approxBlock_posEncoded]
    simp only [approxBlockParams, headEquiv, Equiv.symm_apply_apply, zero_mul,
      Finset.sum_const_zero, zero_add, add_zero, ite_mul, one_mul]
    by_cases hij : j = i
    · subst hij; simp
    · have hij' : i ≠ j := Ne.symm hij; simp [hij, hij']
  have hq0 : (approxBlockParams S c w b bias).headQuery
      ((approxBlockParams S c w b bias).posEncoded X) i t (headEquiv d_i (.inl 0)) = S := by
    rw [TransformerBlock.headQuery_def, ← (embEquiv d_i d_o l).sum_comp]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [approxBlock_posEncoded]; simp [approxBlockParams]
  rw [hk0, hq0]; split_ifs <;> simp

private lemma approxBlock_wO_headValue {d_i d_o l M : ℕ} (S : ℝ) (c : Fin d_o → Fin M → ℝ)
    (w : Fin d_o → Fin M → Fin (EmbDim d_i d_o l) → ℝ)
    (b : Fin d_o → Fin M → ℝ) (bias : Fin d_o → ℝ) (X : Fin d_i → Fin l → ℝ)
    (i : Fin l) (x : EmbSum d_i d_o l) (j : Fin l) :
    (∑ m, (approxBlockParams S c w b bias).wO i (embEquiv d_i d_o l x) m *
      (approxBlockParams S c w b bias).headValue
        ((approxBlockParams S c w b bias).posEncoded X) i j m) =
      match x with
      | .inr (.inr (.inl (i', k))) => if i = i' then X k j else 0
      | _ => 0 := by
  rw [← (headEquiv d_i).sum_comp, Fintype.sum_sum_type]
  have hv : ∀ k : Fin d_i, (approxBlockParams S c w b bias).headValue
      ((approxBlockParams S c w b bias).posEncoded X) i j (headEquiv d_i (.inr k)) = X k j := by
    intro k; rw [TransformerBlock.headValue_def, ← (embEquiv d_i d_o l).sum_comp]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [approxBlock_posEncoded]; simp [approxBlockParams]
  rcases x with k | s | ⟨i', k⟩ | o
  · simp [approxBlockParams]
  · simp [approxBlockParams]
  · simp only [hv]
    have h0 : (∑ m : Fin 1, (approxBlockParams S c w b bias).wO i
        (embEquiv d_i d_o l (.inr (.inr (.inl (i', k))))) (headEquiv d_i (.inl m)) *
        (approxBlockParams S c w b bias).headValue
          ((approxBlockParams S c w b bias).posEncoded X) i j (headEquiv d_i (.inl m))) = 0 := by
      simp [approxBlockParams]
    have hr : ∀ k' : Fin d_i, (approxBlockParams S c w b bias).wO i
        (embEquiv d_i d_o l (.inr (.inr (.inl (i', k))))) (headEquiv d_i (.inr k')) =
        if i = i' ∧ k = k' then 1 else 0 := fun k' ↦ by simp [approxBlockParams]
    rw [h0, zero_add]; simp only [hr]; by_cases hii : i = i' <;> simp [hii]
  · simp [approxBlockParams]

private lemma approxBlock_weightedAttn {d_i d_o l M : ℕ} (S : ℝ) (c : Fin d_o → Fin M → ℝ)
    (w : Fin d_o → Fin M → Fin (EmbDim d_i d_o l) → ℝ)
    (b : Fin d_o → Fin M → ℝ) (bias : Fin d_o → ℝ) (X : Fin d_i → Fin l → ℝ)
    (W : (Fin l → Fin l → ℝ) → Fin l → Fin l → ℝ)
    (x : EmbSum d_i d_o l) (t : Fin l) :
    let p := approxBlockParams S c w b bias; let xpe := p.posEncoded X
    xpe (embEquiv d_i d_o l x) t + ∑ i, ∑ j,
      (∑ m, p.wO i (embEquiv d_i d_o l x) m * p.headValue xpe i j m) *
        W (p.headScore xpe i) t j =
      match x with
      | .inl k => X k t
      | .inr (.inl s) => if s = t then 1 else 0
      | .inr (.inr (.inl (i, k))) => ∑ j, X k j * W (fun j' _ ↦ if j' = i then S else 0) t j
      | .inr (.inr (.inr _)) => 0 := by
  intro p xpe; simp only [xpe, p, approxBlock_posEncoded, approxBlock_wO_headValue]
  rcases x with k | s | ⟨i, k⟩ | o
  · simp
  · simp
  · rw [zero_add, Finset.sum_eq_single i]
    · simp only [↓reduceIte]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 2; ext j' t'; exact approxBlock_headScore S c w b bias X i j' t'
    · intro i' _ hi'
      simp only [ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, ite_eq_right_iff]
      exact fun h ↦ absurd h hi'
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  · simp

private lemma approxBlock_outProj_ffLayer {d_i d_o l M : ℕ} (S : ℝ) (c : Fin d_o → Fin M → ℝ)
    (w : Fin d_o → Fin M → Fin (EmbDim d_i d_o l) → ℝ)
    (b : Fin d_o → Fin M → ℝ) (bias : Fin d_o → ℝ) {A : Fin (EmbDim d_i d_o l) → Fin l → ℝ}
    (hA : ∀ o t, A (embEquiv d_i d_o l (.inr (.inr (.inr o)))) t = 0) (o : Fin d_o) (t : Fin l) :
    (approxBlockParams S c w b bias).outProj ((approxBlockParams S c w b bias).ffLayer A) o t =
      finReluNet (c o) (w o) (b o) (bias o) (fun e ↦ A e t) := by
  let p := approxBlockParams S c w b bias
  rw [TransformerBlock.outProj_def, ← (embEquiv d_i d_o l).sum_comp]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hwOut : (∑ k : Fin d_i, p.wOut o (embEquiv d_i d_o l (.inl k)) *
        p.ffLayer A (embEquiv d_i d_o l (.inl k)) t) +
      ((∑ s : Fin l, p.wOut o (embEquiv d_i d_o l (.inr (.inl s))) *
          p.ffLayer A (embEquiv d_i d_o l (.inr (.inl s))) t) +
        ((∑ jk : Fin l × Fin d_i, p.wOut o (embEquiv d_i d_o l (.inr (.inr (.inl jk)))) *
            p.ffLayer A (embEquiv d_i d_o l (.inr (.inr (.inl jk)))) t) +
          ∑ o' : Fin d_o, p.wOut o (embEquiv d_i d_o l (.inr (.inr (.inr o')))) *
            p.ffLayer A (embEquiv d_i d_o l (.inr (.inr (.inr o')))) t)) =
      p.ffLayer A (embEquiv d_i d_o l (.inr (.inr (.inr o)))) t := by simp [p, approxBlockParams]
  rw [hwOut, TransformerBlock.ffLayer_def, hA o t, zero_add, ← finProdFinEquiv.sum_comp]
  rw [Fintype.sum_prod_type]
  simp only [p, approxBlockParams, Equiv.symm_apply_apply, add_zero, finReluNet,
    add_comm (bias o)]
  congr 1; simp [ite_mul]

private lemma abs_sum_mul_weights_sub_le {l : ℕ} {x w : Fin l → ℝ} {R B : ℝ} (i : Fin l)
    (hR : ∀ j, |x j| ≤ R) (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j : Fin l, w j = 1)
    (hB0 : 0 ≤ B) (hR0 : 0 ≤ R) (hwB : ∀ j, j ≠ i → w j ≤ B) :
    |(∑ j : Fin l, x j * w j) - x i| ≤ 2 * R * (l : ℝ) * B := by
  have hdiff : (∑ j : Fin l, x j * w j) - x i = ∑ j ∈ Finset.univ.erase i, (x j - x i) * w j :=
    calc (∑ j : Fin l, x j * w j) - x i
        = (∑ j : Fin l, x j * w j) - x i * (∑ j : Fin l, w j) := by rw [hw1, mul_one]
      _ = ∑ j : Fin l, (x j - x i) * w j := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; simp [sub_mul]
      _ = (x i - x i) * w i + ∑ j ∈ Finset.univ.erase i, (x j - x i) * w j := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      _ = ∑ j ∈ Finset.univ.erase i, (x j - x i) * w j := by simp
  rw [hdiff]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j ∈ Finset.univ.erase i, |(x j - x i) * w j|
      ≤ ∑ _j ∈ Finset.univ.erase i, (2 * R) * B := Finset.sum_le_sum fun j hj ↦ by
        rw [abs_mul, abs_of_nonneg (hw0 j)]
        have hxj : |x j - x i| ≤ 2 * R :=
          calc |x j - x i| ≤ |x j| + |-x i| := abs_add_le (x j) (-x i)
            _ = |x j| + |x i| := by rw [abs_neg]
            _ ≤ 2 * R := by linarith [hR j, hR i]
        exact mul_le_mul hxj (hwB j (Finset.ne_of_mem_erase hj)) (hw0 j) (by linarith)
    _ ≤ (l : ℝ) * (2 * R * B) := by
        rw [Finset.sum_const, nsmul_eq_mul]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast (Finset.card_le_univ (Finset.univ.erase i)).trans_eq (Fintype.card_fin l)
    _ = 2 * R * (l : ℝ) * B := by ring

private lemma softmax_spike_off_diag_le {l : ℕ} {s : Finset (Fin l)} {i j : Fin l} (hi : i ∈ s)
    (hij : j ≠ i) (S : ℝ) :
    s.softmax (fun m ↦ if m = i then S else 0) j ≤ Real.exp (-S) := by
  rw [Finset.softmax_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hij, Real.exp_zero,
    Real.exp_neg, one_div]
  exact inv_anti₀ (Real.exp_pos S) <| by
    simpa using Finset.single_le_sum (fun m _ ↦ (Real.exp_pos (if m = i then S else 0)).le) hi

private lemma exists_approxBlockParams_of_kernel {d_i d_o l : ℕ} (hl : 0 < l)
    {K : Set (Fin d_i → Fin l → ℝ)} (hK : IsCompact K)
    {f F : (Fin d_i → Fin l → ℝ) → (Fin d_o → Fin l → ℝ)}
    (hFcont : Continuous F) (hFeq : EqOn F f K)
    (P : Fin l → Fin l → Prop) [DecidableRel P]
    (hFmask : ∀ (X : Fin d_i → Fin l → ℝ) (o : Fin d_o) (t : Fin l),
      F (fun k j ↦ if P j t then X k j else 0) o t = F X o t)
    (W : (Fin l → Fin l → ℝ) → Fin l → Fin l → ℝ)
    (hW0 : ∀ sc t j, 0 ≤ W sc t j) (hW1 : ∀ sc t, ∑ j, W sc t j = 1)
    (hWspike : ∀ (i t j : Fin l) (S : ℝ), P i t → j ≠ i →
      W (fun j' _ ↦ if j' = i then S else 0) t j ≤ Real.exp (-S))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (p : TransformerBlock d_i d_o l (EmbDim d_i d_o l) l (1 + d_i) (d_o * M)),
      ∀ u ∈ K, ∀ o t,
        |f u o t - p.outProj (p.ffLayer fun e t' ↦ p.posEncoded u e t' + ∑ i, ∑ j,
          (∑ m, p.wO i e m * p.headValue (p.posEncoded u) i j m) *
            W (p.headScore (p.posEncoded u) i) t' j) o t| < ε := by
  let _ := hl
  obtain ⟨R, hR1, huR⟩ := exists_seq_entry_bound_of_isCompact hK
  have hR0 : 0 ≤ R := zero_le_one.trans hR1
  let d_e := EmbDim d_i d_o l; let E := embEquiv d_i d_o l
  let msk (s : Fin l) (X : Fin d_i → Fin l → ℝ) : Fin d_i → Fin l → ℝ :=
    fun k j ↦ if P j s then X k j else 0
  have hmsk : ∀ s, Continuous (msk s) := fun s ↦ continuous_pi fun k ↦ continuous_pi fun j ↦ by
    by_cases h : P j s
    · simp only [msk, ite_eq_left_iff.mpr fun h' ↦ absurd h h']
      exact (continuous_apply j).comp (continuous_apply k)
    · simp only [msk, ite_eq_right_iff.mpr fun h' ↦ absurd h' h]; exact continuous_const
  let Φ (o : Fin d_o) (z : Fin d_e → ℝ) : ℝ :=
    ∑ s : Fin l, posHat s z * F (msk s (fun k j ↦ z (E (.inr (.inr (.inl (j, k))))))) o s
  have hΦ : ∀ o, Continuous (Φ o) := fun o ↦ contSum fun s ↦ (continuous_posHat s).mul <|
    (continuous_apply s).comp <| (continuous_apply o).comp <| hFcont.comp <|
      (hmsk s).comp <| continuous_pi fun _ ↦ continuous_pi fun _ ↦ continuous_apply _
  obtain ⟨M, c, w, b, bias, δ, S, hδ_pos, hexpS, hStack⟩ :=
    exists_stacked_relu_and_scale (l := l) hR1 hΦ hε
  let p := approxBlockParams S c w b bias
  refine ⟨M, p, fun u hu o t ↦ ?_⟩
  let Aw (e : Fin d_e) (t' : Fin l) : ℝ := p.posEncoded u e t' + ∑ i, ∑ j,
    (∑ m, p.wO i e m * p.headValue (p.posEncoded u) i j m) *
      W (p.headScore (p.posEncoded u) i) t' j
  let zIdeal : Fin d_e → ℝ := fun e ↦ match E.symm e with
    | .inl k => u k t
    | .inr (.inl s) => if s = t then 1 else 0
    | .inr (.inr (.inl (i, k))) => if P i t then u k i else Aw e t
    | .inr (.inr (.inr _)) => 0
  have hzCube : ∀ e, |zIdeal e| ≤ R := fun e ↦ by
    obtain ⟨x, rfl⟩ := E.surjective e; rcases x with k | s | ⟨i, k⟩ | _
    · simpa [zIdeal, E] using huR u hu k t
    · simp only [zIdeal, E, Equiv.symm_apply_apply]; split_ifs <;> simp [hR0, hR1]
    · simp only [zIdeal, E, Equiv.symm_apply_apply]; split_ifs
      · exact huR u hu k i
      · have hg := approxBlock_weightedAttn S c w b bias u W (.inr (.inr (.inl (i, k)))) t
        change Aw (E (.inr (.inr (.inl (i, k))))) t = _ at hg
        rw [hg]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ j : Fin l, |u k j * W (fun j' _ ↦ if j' = i then S else 0) t j|
            ≤ ∑ j : Fin l, R * W (fun j' _ ↦ if j' = i then S else 0) t j :=
              Finset.sum_le_sum fun j _ ↦ by
                rw [abs_mul, abs_of_nonneg (hW0 _ t j)]
                exact mul_le_mul_of_nonneg_right (huR u hu k j) (hW0 _ t j)
          _ = R := by rw [← Finset.mul_sum, hW1, mul_one]
    · simp [zIdeal, E, hR0]
  have hΦ_ideal : Φ o zIdeal = f u o t := by
    have hhat : ∀ s, posHat s zIdeal = if s = t then 1 else 0 :=
      posHat_eq_ite fun s' ↦ by simp [zIdeal, E]
    have hpref : msk t (fun k j ↦ zIdeal (E (.inr (.inr (.inl (j, k)))))) = msk t u := by
      ext k j; simp only [msk, zIdeal, E, Equiv.symm_apply_apply]; split_ifs <;> rfl
    simp only [Φ, hhat, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    rw [hpref, hFmask u o t, hFeq hu]
  have hAw_out : ∀ o' t', Aw (E (.inr (.inr (.inr o')))) t' = 0 := fun o' t' ↦
    approxBlock_weightedAttn S c w b bias u W (.inr (.inr (.inr o'))) t'
  have hp_eq : p.outProj (p.ffLayer Aw) o t =
      finReluNet (c o) (w o) (b o) (bias o) (fun e ↦ Aw e t) :=
    approxBlock_outProj_ffLayer S c w b bias hAw_out o t
  have hAz : ∀ e : Fin d_e, |Aw e t - zIdeal e| ≤ δ := fun e ↦ by
    obtain ⟨x, rfl⟩ := E.surjective e
    have hx := approxBlock_weightedAttn S c w b bias u W x t
    change Aw (E x) t = _ at hx; rcases x with k | s | ⟨i, k⟩ | o'
    · simp [hx, zIdeal, E, hδ_pos.le]
    · simp [hx, zIdeal, E, hδ_pos.le]
    · simp only [zIdeal, E, Equiv.symm_apply_apply]; split_ifs with hit
      · rw [hx]
        exact (abs_sum_mul_weights_sub_le i (huR u hu k) (fun j ↦ hW0 _ t j) (hW1 _ t)
          (Real.exp_pos (-S)).le hR0 (fun j hj ↦ hWspike i t j S hit hj)).trans hexpS
      · simp [hδ_pos.le]
    · simp [hx, zIdeal, E, hδ_pos.le]
  rw [← hΦ_ideal, hp_eq]; exact hStack o zIdeal (fun e ↦ Aw e t) hzCube hAz

/-! ### Repaired Universal Approximation for Standard Transformers -/

/-- Entrywise universal approximation on compact sequence sets `K` by single-block transformers in
`transformerClass d_i d_o l v`. -/
theorem universal_approx_transformers_sup {d_i d_o l : ℕ} {K : Set (Fin d_i → Fin l → ℝ)}
    (hK : IsCompact K) {f : (Fin d_i → Fin l → ℝ) → (Fin d_o → Fin l → ℝ)} (hf : ContinuousOn f K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v : ℕ, ∃ g ∈ transformerClass d_i d_o l v, ∀ u ∈ K, ∀ o t, |f u o t - g u o t| < ε := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · exact ⟨0, (⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ : TransformerBlock d_i d_o 0 0 0 0 0).eval,
      ⟨0, 0, 0, 0, le_rfl, _, rfl⟩, fun _ _ _ t ↦ Fin.elim0 t⟩
  have : NeZero l := ⟨hl.ne'⟩
  obtain ⟨F, hFcont, hFeq⟩ := exists_continuous_eqOn_of_isCompact hK hf
  obtain ⟨M, p, hp⟩ := exists_approxBlockParams_of_kernel hl hK hFcont hFeq (fun _ _ ↦ True)
    (fun X o t ↦ by simp)
    (fun sc t₀ j ↦ (Finset.univ : Finset (Fin l)).softmax (fun j' ↦ sc j' t₀) j)
    (fun _ _ j ↦ Finset.softmax_nonneg _ _ j)
    (fun _ _ ↦ Finset.sum_softmax Finset.univ_nonempty _)
    (fun i _ _ S _ hj ↦ softmax_spike_off_diag_le (Finset.mem_univ i) hj S) hε
  exact ⟨EmbDim d_i d_o l + l + (1 + d_i) + d_o * M, p.eval,
    ⟨EmbDim d_i d_o l, l, 1 + d_i, d_o * M, le_rfl, p, rfl⟩, hp⟩

/-- Repaired sequence-to-sequence universal approximation theorem for transformers in `seqL1Dist`
on compact sets `K`. -/
theorem universal_approx_transformers {d_i d_o l : ℕ} {K : Set (Fin d_i → Fin l → ℝ)}
    (hK : IsCompact K) {f : (Fin d_i → Fin l → ℝ) → (Fin d_o → Fin l → ℝ)} (hf : ContinuousOn f K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v : ℕ, ∃ g ∈ transformerClass d_i d_o l v, ∀ u ∈ K, seqL1Dist (f u) (g u) ≤ ε := by
  have hη : 0 < ε / ((d_o : ℝ) * (l : ℝ) + 1) := div_pos hε (by positivity)
  obtain ⟨v, g, hg, hsup⟩ := universal_approx_transformers_sup hK hf hη
  exact ⟨v, g, hg, fun u hu ↦ (seqL1Dist_lt_of_abs_sub_lt hε (hsup u hu)).le⟩

/-- Universal approximation by the full union class `transformerUnionClass d_i d_o l`. -/
theorem universal_approx_transformers_union {d_i d_o l : ℕ} {K : Set (Fin d_i → Fin l → ℝ)}
    (hK : IsCompact K) {f : (Fin d_i → Fin l → ℝ) → (Fin d_o → Fin l → ℝ)} (hf : ContinuousOn f K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ transformerUnionClass d_i d_o l, ∀ u ∈ K, seqL1Dist (f u) (g u) ≤ ε := by
  obtain ⟨v, g, hg, happrox⟩ := universal_approx_transformers hK hf hε
  exact ⟨g, mem_transformerUnionClass_iff.mpr ⟨v, hg⟩, happrox⟩

private lemma exists_pos_ball_subset_of_isCompact_mapsTo {α β : Type*} [TopologicalSpace α]
    [MetricSpace β] {K : Set α} (hK : IsCompact K) {f : α → β} (hf : ContinuousOn f K)
    {Z : Set β} (hZ : IsOpen Z) (hKZ : MapsTo f K Z) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ K, Metric.ball (f u) δ ⊆ Z := by
  classical
  have hC : IsCompact (f '' K) := hK.image_of_continuousOn hf
  choose r hr_pos hr_sub using fun y : f '' K ↦ Metric.isOpen_iff.mp hZ y.1 (hKZ.image_subset y.2)
  obtain ⟨T, hTcov⟩ := hC.elim_finite_subcover (fun y : f '' K ↦ Metric.ball y.1 (r y / 2))
    (fun _ ↦ Metric.isOpen_ball)
    (fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (half_pos (hr_pos ⟨y, hy⟩))⟩)
  rcases T.eq_empty_or_nonempty with rfl | hTne
  · refine ⟨1, zero_lt_one, fun u hu ↦ ?_⟩
    have := hTcov (mem_image_of_mem f hu); simp at this
  · refine ⟨T.inf' hTne (fun y ↦ r y / 2),
      (Finset.lt_inf'_iff hTne).mpr fun y _ ↦ half_pos (hr_pos y), fun u hu z hz ↦ ?_⟩
    obtain ⟨y, hyT, huy⟩ := mem_iUnion₂.mp (hTcov (mem_image_of_mem f hu))
    refine hr_sub y (Metric.mem_ball.mpr ?_)
    have hδle : T.inf' hTne (fun y' ↦ r y' / 2) ≤ r y / 2 := Finset.inf'_le _ hyT
    linarith [Metric.mem_ball.mp hz, Metric.mem_ball.mp huy, dist_triangle z (f u) y.1]

private lemma mapsTo_and_seqL1Dist_of_sup {d_i d_o l : ℕ} {K : Set (Fin d_i → Fin l → ℝ)}
    {Z : Set (Fin d_o → Fin l → ℝ)} {f g : (Fin d_i → Fin l → ℝ) → (Fin d_o → Fin l → ℝ)}
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hball : ∀ u ∈ K, Metric.ball (f u) δ ⊆ Z)
    (hsup : ∀ u ∈ K, ∀ o t, |f u o t - g u o t| < min (ε / ((d_o : ℝ) * (l : ℝ) + 1)) δ) :
    MapsTo g K Z ∧ ∀ u ∈ K, seqL1Dist (f u) (g u) ≤ ε :=
  ⟨fun u hu ↦ hball u hu <| by
    rw [Metric.mem_ball, dist_pi_lt_iff hδ]; intro o; rw [dist_pi_lt_iff hδ]; intro t
    rw [Real.dist_eq, abs_sub_comm]; exact (hsup u hu o t).trans_le (min_le_right _ _),
   fun u hu ↦ (seqL1Dist_lt_of_abs_sub_lt hε fun o t ↦
    (hsup u hu o t).trans_le (min_le_left _ _)).le⟩

/-- Universal approximation for transformers preserving an open codomain `Z` whenever
`MapsTo f K Z` holds on compact `K`. -/
theorem universal_approx_transformers_open_codomain {d_i d_o l : ℕ}
    {K : Set (Fin d_i → Fin l → ℝ)} (hK : IsCompact K) {Z : Set (Fin d_o → Fin l → ℝ)}
    (hZ : IsOpen Z) {f : (Fin d_i → Fin l → ℝ) → (Fin d_o → Fin l → ℝ)} (hf : ContinuousOn f K)
    (hKZ : MapsTo f K Z) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : ℕ, ∃ g ∈ transformerClass d_i d_o l v,
      MapsTo g K Z ∧ ∀ u ∈ K, seqL1Dist (f u) (g u) ≤ ε := by
  obtain ⟨δ, hδ, hball⟩ := exists_pos_ball_subset_of_isCompact_mapsTo hK hf hZ hKZ
  obtain ⟨v, g, hg, hsup⟩ := universal_approx_transformers_sup hK hf
    (ε := min (ε / ((d_o : ℝ) * (l : ℝ) + 1)) δ) (lt_min (div_pos hε (by positivity)) hδ)
  exact ⟨v, g, hg, mapsTo_and_seqL1Dist_of_sup hε hδ hball hsup⟩

/-! ### Causal Sequence-to-Sequence Transformer Universal Approximation -/

/-- Entrywise universal approximation on compact sets `K` for causal sequence-to-sequence maps by
causally masked transformers in `causalTransformerClass d_i d_o l v`. -/
theorem universal_approx_causal_transformers_sup {d_i d_o l : ℕ}
    {K : Set (Fin d_i → Fin l → ℝ)} (hK : IsCompact K)
    {f : (Fin d_i → Fin l → ℝ) → (Fin d_o → Fin l → ℝ)}
    (hcausal : IsCausalSeqMap f) (hf : ContinuousOn f K) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : ℕ, ∃ g ∈ causalTransformerClass d_i d_o l v,
      IsCausalSeqMap g ∧ ∀ u ∈ K, ∀ o t, |f u o t - g u o t| < ε := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · exact ⟨0, (⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ :
        TransformerBlock d_i d_o 0 0 0 0 0).causalEval,
      ⟨0, 0, 0, 0, le_rfl, _, rfl⟩, isCausalSeqMap_causalEval _, fun _ _ _ t ↦ Fin.elim0 t⟩
  obtain ⟨F, hFcont, hFcausal, hFeq⟩ :=
    exists_continuous_isCausalSeqMap_eqOn_of_isCompact hK hcausal hf
  obtain ⟨M, p, hp⟩ := exists_approxBlockParams_of_kernel hl hK hFcont hFeq (· ≤ ·)
    hFcausal.apply_prefixZeroMask causalSoftmaxWeight causalSoftmaxWeight_nonneg
    sum_causalSoftmaxWeight_eq_one
    (fun i t j S hit hj ↦ by
      by_cases hjt : j ≤ t
      · rw [causalSoftmaxWeight_of_le _ hjt]
        exact softmax_spike_off_diag_le (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hit⟩) hj S
      · rw [causalSoftmaxWeight_of_gt _ (lt_of_not_ge hjt)]; exact (Real.exp_pos (-S)).le) hε
  exact ⟨EmbDim d_i d_o l + l + (1 + d_i) + d_o * M, p.causalEval,
    ⟨EmbDim d_i d_o l, l, 1 + d_i, d_o * M, le_rfl, p, rfl⟩, isCausalSeqMap_causalEval p, hp⟩

/-- Universal approximation in `seqL1Dist` for causal sequence-to-sequence maps on compact sets
`K` by causally masked transformers in `causalTransformerClass d_i d_o l v`. -/
theorem universal_approx_causal_transformers {d_i d_o l : ℕ}
    {K : Set (Fin d_i → Fin l → ℝ)} (hK : IsCompact K)
    {f : (Fin d_i → Fin l → ℝ) → (Fin d_o → Fin l → ℝ)}
    (hcausal : IsCausalSeqMap f) (hf : ContinuousOn f K) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : ℕ, ∃ g ∈ causalTransformerClass d_i d_o l v,
      IsCausalSeqMap g ∧ ∀ u ∈ K, seqL1Dist (f u) (g u) ≤ ε := by
  have hη : 0 < ε / ((d_o : ℝ) * (l : ℝ) + 1) := div_pos hε (by positivity)
  obtain ⟨v, g, hg, hc, hsup⟩ := universal_approx_causal_transformers_sup hK hcausal hf hη
  exact ⟨v, g, hg, hc, fun u hu ↦ (seqL1Dist_lt_of_abs_sub_lt hε (hsup u hu)).le⟩

/-- Causal universal approximation preserving an open codomain `Z` whenever `MapsTo f K Z` holds
on compact `K`. -/
theorem universal_approx_causal_transformers_open_codomain {d_i d_o l : ℕ}
    {K : Set (Fin d_i → Fin l → ℝ)} (hK : IsCompact K) {Z : Set (Fin d_o → Fin l → ℝ)}
    (hZ : IsOpen Z) {f : (Fin d_i → Fin l → ℝ) → (Fin d_o → Fin l → ℝ)}
    (hcausal : IsCausalSeqMap f) (hf : ContinuousOn f K) (hKZ : MapsTo f K Z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v : ℕ, ∃ g ∈ causalTransformerClass d_i d_o l v,
      IsCausalSeqMap g ∧ MapsTo g K Z ∧ ∀ u ∈ K, seqL1Dist (f u) (g u) ≤ ε := by
  obtain ⟨δ, hδ, hball⟩ := exists_pos_ball_subset_of_isCompact_mapsTo hK hf hZ hKZ
  obtain ⟨v, g, hg, hc, hsup⟩ := universal_approx_causal_transformers_sup hK hcausal hf
    (ε := min (ε / ((d_o : ℝ) * (l : ℝ) + 1)) δ) (lt_min (div_pos hε (by positivity)) hδ)
  exact ⟨v, g, hg, hc, mapsTo_and_seqL1Dist_of_sup hε hδ hball hsup⟩

/-! ### Final-Time Readout Equivalence and Scalar Causal Transformer Universal Approximation -/

@[simp, grind =] theorem causalSoftmaxWeight_last {l : ℕ} (scores : Fin (l + 1) → Fin (l + 1) → ℝ)
    (j : Fin (l + 1)) :
    causalSoftmaxWeight scores (Fin.last l) j =
      (Finset.univ : Finset (Fin (l + 1))).softmax (fun m ↦ scores m (Fin.last l)) j := by
  rw [causalSoftmaxWeight_of_le scores (Fin.le_last j)]
  have hfilt : Finset.univ.filter (· ≤ Fin.last l) = (Finset.univ : Finset (Fin (l + 1))) := by
    ext m; simp [Fin.le_last]
  rw [hfilt]

namespace TransformerBlock
@[simp, grind =] theorem causalAttnLayer_last_eq_attnLayer_last {d_i d_o l d_e h d_m d_r : ℕ}
    (p : TransformerBlock d_i d_o (l + 1) d_e h d_m d_r)
    (Xpe : Fin d_e → Fin (l + 1) → ℝ) (e : Fin d_e) :
    p.causalAttnLayer Xpe e (Fin.last l) = p.attnLayer Xpe e (Fin.last l) := by
  simp [causalAttnLayer_def, attnLayer_def]
/-- At the final time step `Fin.last l`, causally masked evaluation `p.causalEval` coincides with
unmasked evaluation `p.eval`. -/
@[simp, grind =] theorem causalEval_last_eq_eval_last {d_i d_o l d_e h d_m d_r : ℕ}
    (p : TransformerBlock d_i d_o (l + 1) d_e h d_m d_r)
    (X : Fin d_i → Fin (l + 1) → ℝ) (o : Fin d_o) :
    p.causalEval X o (Fin.last l) = p.eval X o (Fin.last l) := by
  simp [causalEval_def, eval_def, outProj_def, ffLayer_def]
end TransformerBlock

@[simp, grind =] theorem seqFinalReadout_causalEval_eq_eval {d_i l d_e h d_m d_r : ℕ}
    (p : TransformerBlock d_i 1 (l + 1) d_e h d_m d_r) (X : Fin d_i → Fin (l + 1) → ℝ) :
    seqFinalReadout p.causalEval X = p.eval X 0 (Fin.last l) := by simp [seqFinalReadout_def]

/-- Joint monotonicity of `boundedCausalScalarTransformerClass` in the neuron budget `v` and
parameter bound `B`. -/
theorem boundedCausalScalarTransformerClass_mono {d_i l v₁ v₂ : ℕ} {B₁ B₂ : ℝ}
    (hv : v₁ ≤ v₂) (hB : B₁ ≤ B₂) :
    boundedCausalScalarTransformerClass d_i l v₁ B₁ ⊆
      boundedCausalScalarTransformerClass d_i l v₂ B₂ := by
  rintro g ⟨d_e, h, d_m, d_r, hbud, p, hpB, rfl⟩
  exact ⟨d_e, h, d_m, d_r, hbud.trans hv, p, hpB.mono hB, rfl⟩

/-- Universal approximation on compact sets `K` for scalar potentials on length-`(l + 1)`
sequences by final-readout causal transformers in `causalScalarTransformerClass d_i l v`. -/
theorem universal_approx_causalScalarTransformers {d_i l : ℕ}
    {K : Set (Fin d_i → Fin (l + 1) → ℝ)} (hK : IsCompact K)
    {f : (Fin d_i → Fin (l + 1) → ℝ) → ℝ} (hf : ContinuousOn f K) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : ℕ, ∃ g ∈ causalScalarTransformerClass d_i l v, ∀ u ∈ K, |f u - g u| < ε := by
  let F : (Fin d_i → Fin (l + 1) → ℝ) → (Fin 1 → Fin (l + 1) → ℝ) := fun u _ _ ↦ f u
  have hF : ContinuousOn F K := continuousOn_pi.mpr fun _ ↦ continuousOn_pi.mpr fun _ ↦ hf
  obtain ⟨v, _, ⟨d_e, h, d_m, d_r, hbud, p, rfl⟩, hsup⟩ :=
    universal_approx_transformers_sup hK hF hε
  refine ⟨v, seqFinalReadout p.causalEval, ⟨p.causalEval, ⟨d_e, h, d_m, d_r, hbud, p, rfl⟩, rfl⟩,
    fun u hu ↦ ?_⟩
  simpa [F] using hsup u hu 0 (Fin.last l)

/-- Parameter-bounded scalar causal transformer universal approximation: for every continuous `f`
on compact `K` and `ε > 0`, there exist `v : ℕ`, `B ≥ 0`, and
`g ∈ boundedCausalScalarTransformerClass d_i l v B` uniformly within `ε` of `f` on `K`. -/
theorem universal_approx_boundedCausalScalarTransformers {d_i l : ℕ}
    {K : Set (Fin d_i → Fin (l + 1) → ℝ)} (hK : IsCompact K)
    {f : (Fin d_i → Fin (l + 1) → ℝ) → ℝ} (hf : ContinuousOn f K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (v : ℕ) (B : ℝ), 0 ≤ B ∧ ∃ g ∈ boundedCausalScalarTransformerClass d_i l v B,
      ∀ u ∈ K, |f u - g u| < ε := by
  obtain ⟨v, g, hg, happrox⟩ := universal_approx_causalScalarTransformers hK hf hε
  obtain ⟨B, hB0, hgB⟩ := exists_mem_boundedCausalScalarTransformerClass_of_mem hg
  exact ⟨v, B, hB0, g, hgB, happrox⟩

end Papers.arxiv_2402_06919
