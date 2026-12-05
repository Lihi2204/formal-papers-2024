module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Dobrick, Florian G. Martin,
   "Well-posedness and long-term behaviour of buffered flows in infinite networks",
   arXiv:2404.14090, https://arxiv.org/abs/2404.14090. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_14090.BufferedNetwork

/-!
# Irreducibility of the Transposed Weighted Adjacency Operator and Keicher's Fixed-Space Theorem

This module formalizes Banach-lattice operator irreducibility for bounded positive operators,
strict monotonicity of the `AL`-norm on positive cones, the equivalence between strong connectivity
of a buffered network graph and irreducibility of `net.adjOp` on `ℓ¹(E)`, and Keicher's theorem on
one-dimensional strictly positive fixed spaces of irreducible stochastic operators from
Alexander Dobrick and Florian G. Martin,
*Well-posedness and long-term behaviour of buffered flows in infinite networks*
(`arXiv:2404.14090`).

## Main declarations

- `Papers.«arxiv-2404.14090».IsIrreducibleOperator`
- `Papers.«arxiv-2404.14090».isIrreducibleOperator_def`
- `Papers.«arxiv-2404.14090».isIrreducibleOperator_iff`
- `Papers.«arxiv-2404.14090».isIrreducibleOperator_iff_coe_set`
- `Papers.«arxiv-2404.14090».eq_of_nonneg_of_le_of_norm_eq`
- `Papers.«arxiv-2404.14090».BufferedNetwork.isStronglyConnected_iff_isIrreducible_adjOp`
- `Papers.«arxiv-2404.14090».BufferedNetwork.fixedSpace_adjOp_dim_one_and_pos`

## Source correspondence

- Proposition 5.1 (`\label{proposition:adjacency-matrix-irreducible}`), lines 720–725:
  `IsIrreducibleOperator`, `BufferedNetwork.isStronglyConnected_iff_isIrreducible_adjOp`.
- Keicher's fixed-space theorem cited in Proposition 5.3, line 765:
  `BufferedNetwork.fixedSpace_adjOp_dim_one_and_pos`.
-/

@[expose] public section

namespace Papers.arxiv_2404_14090

open Filter MeasureTheory Metric Relation Set Topology
open scoped ENNReal NNReal

/-- A bounded linear operator `T` on a real normed Riesz space `X` is *irreducible* if `T` is
positive and admits no closed `T`-invariant lattice ideals other than `⊥` and `⊤`. -/
def IsIrreducibleOperator {X : Type*} [NormedAddCommGroup X] [Lattice X] [NormedSpace ℝ X]
    (T : X →L[ℝ] X) : Prop :=
  (∀ ⦃x : X⦄, 0 ≤ x → 0 ≤ T x) ∧
    ∀ I : Submodule ℝ X, IsClosed (I : Set X) → IsLatticeIdeal I →
      (∀ x ∈ I, T x ∈ I) → I = ⊥ ∨ I = ⊤

theorem isIrreducibleOperator_def {X : Type*} [NormedAddCommGroup X] [Lattice X] [NormedSpace ℝ X]
    (T : X →L[ℝ] X) :
    IsIrreducibleOperator T =
      ((∀ ⦃x : X⦄, 0 ≤ x → 0 ≤ T x) ∧
        ∀ I : Submodule ℝ X, IsClosed (I : Set X) → IsLatticeIdeal I →
          (∀ x ∈ I, T x ∈ I) → I = ⊥ ∨ I = ⊤) := rfl

@[simp, grind =]
theorem isIrreducibleOperator_iff {X : Type*} [NormedAddCommGroup X] [Lattice X] [NormedSpace ℝ X]
    (T : X →L[ℝ] X) :
    IsIrreducibleOperator T ↔
      (∀ ⦃x : X⦄, 0 ≤ x → 0 ≤ T x) ∧
        ∀ I : Submodule ℝ X, IsClosed (I : Set X) → IsLatticeIdeal I →
          (∀ x ∈ I, T x ∈ I) → I = ⊥ ∨ I = ⊤ := Iff.rfl

/-- Equivalent underlying-set characterization of `IsIrreducibleOperator` in terms of `{0}` and
`Set.univ`. -/
theorem isIrreducibleOperator_iff_coe_set {X : Type*} [NormedAddCommGroup X] [Lattice X]
    [NormedSpace ℝ X] (T : X →L[ℝ] X) :
    IsIrreducibleOperator T ↔
      (∀ ⦃x : X⦄, 0 ≤ x → 0 ≤ T x) ∧
        ∀ I : Submodule ℝ X, IsClosed (I : Set X) → IsLatticeIdeal I →
          (∀ x ∈ I, T x ∈ I) → (I : Set X) = {0} ∨ (I : Set X) = Set.univ := by
  simp only [isIrreducibleOperator_iff]
  refine and_congr_right fun _ ↦ forall₄_congr fun I _ _ _ ↦ ?_
  rw [← SetLike.coe_set_eq (p := I) (q := ⊥), ← SetLike.coe_set_eq (p := I) (q := ⊤),
    Submodule.bot_coe, Submodule.top_coe]

/-- Strict monotonicity of the norm on the positive cone of any abstract `L`-space: if
`0 ≤ u ≤ v` and `‖u‖ = ‖v‖`, then `u = v`. -/
theorem eq_of_nonneg_of_le_of_norm_eq {E : Type*} [NormedAddCommGroup E] [PartialOrder E]
    [IsOrderedAddMonoid E] [HasALNorm E] {u v : E} (hu : 0 ≤ u) (huv : u ≤ v)
    (hnorm : ‖u‖ = ‖v‖) : u = v := by
  have hadd := norm_add_eq_add_of_nonneg hu (sub_nonneg.mpr huv)
  rw [add_sub_cancel] at hadd
  exact (sub_eq_zero.mp (norm_eq_zero.mp (by linarith))).symm

private def coordIdeal {ι : Type*} (S : Set ι) : Submodule ℝ (lp (fun _ : ι ↦ ℝ) 1) where
  carrier := {x | ∀ i ∉ S, x i = 0}
  add_mem' hx hy i hi := by simp [hx i hi, hy i hi]
  zero_mem' _ _ := rfl
  smul_mem' c x hx i hi := by simp [hx i hi]

private lemma mem_coordIdeal_iff {ι : Type*} {S : Set ι} {x : lp (fun _ : ι ↦ ℝ) 1} :
    x ∈ coordIdeal S ↔ ∀ i ∉ S, x i = 0 := Iff.rfl

private lemma isClosed_coordIdeal {ι : Type*} (S : Set ι) :
    IsClosed (coordIdeal S : Set (lp (fun _ : ι ↦ ℝ) 1)) := by
  have heq : (coordIdeal S : Set (lp (fun _ : ι ↦ ℝ) 1)) =
      ⋂ i ∈ Sᶜ, (lp.evalCLM ℝ (fun _ : ι ↦ ℝ) 1 i) ⁻¹' {(0 : ℝ)} := by
    ext x
    change (∀ i ∉ S, x i = 0) ↔ x ∈ ⋂ i ∈ Sᶜ, (lp.evalCLM ℝ (fun _ : ι ↦ ℝ) 1 i) ⁻¹' {(0 : ℝ)}
    simp [lp.evalCLM]
  rw [heq]
  exact isClosed_biInter fun i _ ↦ isClosed_singleton.preimage
    (lp.evalCLM ℝ (fun _ : ι ↦ ℝ) 1 i).continuous

private lemma isLatticeIdeal_coordIdeal {ι : Type*} (S : Set ι) :
    IsLatticeIdeal (coordIdeal S) := by
  rw [isLatticeIdeal_iff]
  intro x y hy hxy i hi
  exact abs_nonpos_iff.mp (by simpa [lp.abs_apply, hy i hi] using hxy i)

private lemma eq_coordIdeal_of_isClosed_isLatticeIdeal {ι : Type*} [DecidableEq ι]
    {I : Submodule ℝ (lp (fun _ : ι ↦ ℝ) 1)}
    (hclosed : IsClosed (I : Set (lp (fun _ : ι ↦ ℝ) 1)))
    (hideal : IsLatticeIdeal I) :
    I = coordIdeal {i : ι | lp.single (E := fun _ : ι ↦ ℝ) 1 i (1 : ℝ) ∈ I} := by
  set S : Set ι := {i : ι | lp.single (E := fun _ : ι ↦ ℝ) 1 i (1 : ℝ) ∈ I}
  ext x
  refine ⟨fun hx i hi ↦ ?_, fun hx ↦ ?_⟩
  · by_contra hne
    have habs_pos : 0 < |x i| := abs_pos.mpr hne
    have hy : |x i|⁻¹ • x ∈ I := I.smul_mem |x i|⁻¹ hx
    have hle : |lp.single (E := fun _ : ι ↦ ℝ) 1 i (1 : ℝ)| ≤ |(|x i|⁻¹ • x)| := fun j ↦ by
      rcases eq_or_ne j i with rfl | hji
      · simp [lp.abs_apply, abs_of_pos (inv_pos.mpr habs_pos), inv_mul_cancel₀ habs_pos.ne']
      · change |lp.single (E := fun _ : ι ↦ ℝ) 1 i (1 : ℝ) j| ≤ |(|x i|⁻¹ • x) j|
        rw [lp.single_apply_ne (E := fun _ : ι ↦ ℝ) 1 i 1 hji, abs_zero]
        exact abs_nonneg _
    exact hi ((isLatticeIdeal_iff I).mp hideal hy hle)
  · have hsingle : ∀ i : ι, lp.single (E := fun _ : ι ↦ ℝ) 1 i (x i) ∈ I := fun i ↦ by
      by_cases hi : i ∈ S
      · have hsm : x i • lp.single (E := fun _ : ι ↦ ℝ) 1 i (1 : ℝ) ∈ I := I.smul_mem (x i) hi
        have heq : x i • lp.single (E := fun _ : ι ↦ ℝ) 1 i (1 : ℝ) =
            lp.single (E := fun _ : ι ↦ ℝ) 1 i (x i) := by
          ext j
          rcases eq_or_ne j i with rfl | hji
          · simp
          · simp [hji]
        exact heq ▸ hsm
      · simp [hx i hi]
    exact hclosed.mem_of_tendsto (lp.hasSum_single ENNReal.one_ne_top x)
      (Eventually.of_forall fun s ↦ I.sum_mem fun i _ ↦ hsingle i)

private lemma coordIdeal_eq_bot_iff {ι : Type*} {S : Set ι} : coordIdeal S = ⊥ ↔ S = ∅ := by
  classical
  refine ⟨fun h ↦ eq_empty_iff_forall_notMem.mpr fun i hi ↦ ?_, fun h ↦ ?_⟩
  · have hmem : lp.single (E := fun _ : ι ↦ ℝ) 1 i (1 : ℝ) ∈ coordIdeal S := fun j hj ↦
      lp.single_apply_ne (E := fun _ : ι ↦ ℝ) 1 i 1 fun hji ↦ hj (hji ▸ hi)
    rw [h, Submodule.mem_bot] at hmem
    have h1 : lp.single (E := fun _ : ι ↦ ℝ) 1 i (1 : ℝ) i = 0 := by simp [hmem]
    simp at h1
  · subst h; ext x
    simp only [mem_coordIdeal_iff, mem_empty_iff_false, not_false_eq_true, forall_true_left,
      Submodule.mem_bot]
    exact ⟨fun hx ↦ by ext i; exact hx i, fun hx _ ↦ by simp [hx]⟩

private lemma coordIdeal_eq_top_iff {ι : Type*} {S : Set ι} :
    coordIdeal S = ⊤ ↔ S = Set.univ := by
  classical
  refine ⟨fun h ↦ eq_univ_iff_forall.mpr fun i ↦ ?_, fun h ↦ ?_⟩
  · by_contra hi
    have hmem : lp.single (E := fun _ : ι ↦ ℝ) 1 i (1 : ℝ) ∈ coordIdeal S := by rw [h]; trivial
    have h1 : lp.single (E := fun _ : ι ↦ ℝ) 1 i (1 : ℝ) i = 0 := hmem i hi
    simp at h1
  · subst h; ext x; simp [mem_coordIdeal_iff]

namespace BufferedNetwork

variable {V : Type*} [Nonempty V] [Countable V] (net : BufferedNetwork V)

private lemma coordIdeal_adjOp_invariant_iff {S : Set net.Edge} :
    (∀ x ∈ coordIdeal S, net.adjOp x ∈ coordIdeal S) ↔
      ∀ k ∈ S, ∀ e : net.Edge, net.head k = net.tail e → e ∈ S := by
  classical
  refine ⟨fun hinv k hk e hke ↦ ?_, fun hstep x hx e he ↦ ?_⟩
  · by_contra he
    have hx : lp.single (E := fun _ : net.Edge ↦ ℝ) 1 k (1 : ℝ) ∈ coordIdeal S := fun j hj ↦
      lp.single_apply_ne (E := fun _ : net.Edge ↦ ℝ) 1 k 1 fun hjk ↦ hj (hjk ▸ hk)
    have hzero : net.adjOp (lp.single (E := fun _ : net.Edge ↦ ℝ) 1 k (1 : ℝ)) e = 0 :=
      hinv _ hx e he
    have hval : net.adjOp (lp.single (E := fun _ : net.Edge ↦ ℝ) 1 k (1 : ℝ)) e =
        net.weight (net.tail e) e := by
      rw [adjOp_apply, tsum_eq_single k (fun j hj ↦ by
        rw [lp.single_apply_ne (E := fun _ : net.Edge ↦ ℝ) 1 k 1 hj, mul_zero])]
      simp [hke]
    rw [hval] at hzero
    exact (net.weight_pos_of_eq_tail e).ne' hzero
  · rw [adjOp_apply]
    refine (tsum_congr fun k ↦ ?_).trans tsum_zero
    by_cases hke : net.head k = net.tail e
    · rw [hx k (fun hkS ↦ he (hstep k hkS e hke)), mul_zero]
    · rw [net.adjMatrix_eq_weight_head, net.weight_eq_zero_of_ne_tail _ _ hke, zero_mul]

/-- The underlying graph of `net` is strongly connected if and only if the transposed weighted
adjacency operator `net.adjOp` on `ℓ¹(E)` is irreducible. -/
theorem isStronglyConnected_iff_isIrreducible_adjOp :
    net.graph.IsStronglyConnected ↔ IsIrreducibleOperator net.adjOp := by
  classical
  refine ⟨fun hconn ↦ ⟨fun _ hx ↦ net.adjOp_nonneg hx, fun I hclosed hideal hinv ↦ ?_⟩,
    fun ⟨_, hirr⟩ u v ↦ ?_⟩
  · set S : Set net.Edge := {e | lp.single (E := fun _ : net.Edge ↦ ℝ) 1 e (1 : ℝ) ∈ I}
    have hIS : I = coordIdeal S := eq_coordIdeal_of_isClosed_isLatticeIdeal hclosed hideal
    rw [hIS] at hinv ⊢
    rw [coordIdeal_eq_bot_iff, coordIdeal_eq_top_iff]
    by_cases hS : S = ∅
    · exact .inl hS
    · right
      obtain ⟨k₀, hk₀⟩ := nonempty_iff_ne_empty.mpr hS
      have hstep := (net.coordIdeal_adjOp_invariant_iff).mp hinv
      have hreach : ∀ w : V, ReflTransGen net.graph.Adj (net.head k₀) w →
          ∃ k ∈ S, net.head k = w := fun w hw ↦ by
        induction hw with
        | refl => exact ⟨k₀, hk₀, rfl⟩
        | @tail a b _ hab ih =>
          obtain ⟨k, hkS, hka⟩ := ih
          exact ⟨⟨(a, b), hab⟩, hstep k hkS ⟨(a, b), hab⟩ hka, rfl⟩
      refine eq_univ_of_forall fun e ↦ ?_
      obtain ⟨k, hkS, hke⟩ := hreach (net.tail e) (hconn (net.head k₀) (net.tail e))
      exact hstep k hkS e hke
  · let S : Set net.Edge := {e | ReflTransGen net.graph.Adj u (net.tail e)}
    have hinv : ∀ x ∈ coordIdeal S, net.adjOp x ∈ coordIdeal S :=
      (net.coordIdeal_adjOp_invariant_iff).mpr fun k hk e hke ↦ by
        change ReflTransGen net.graph.Adj u (net.tail e)
        rw [← hke]
        exact hk.tail (net.adj_tail_head k)
    obtain ⟨w, hw⟩ := net.hasOutgoing u
    have hne_bot : coordIdeal S ≠ ⊥ := by
      rw [ne_eq, coordIdeal_eq_bot_iff]
      exact nonempty_iff_ne_empty.mp ⟨⟨(u, w), hw⟩, .refl⟩
    have huniv : S = Set.univ := coordIdeal_eq_top_iff.mp <|
      (hirr (coordIdeal S) (isClosed_coordIdeal S) (isLatticeIdeal_coordIdeal S) hinv).resolve_left
        hne_bot
    obtain ⟨z, hz⟩ := net.hasOutgoing v
    exact (huniv ▸ mem_univ (⟨(v, z), hz⟩ : net.Edge) : ⟨(v, z), hz⟩ ∈ S)

private lemma adjOp_posPart_and_negPart_of_fix {x : net.EdgeL1} (hx : net.adjOp x = x) :
    net.adjOp x⁺ = x⁺ ∧ net.adjOp x⁻ = x⁻ := by
  have hmono : Monotone net.adjOp := IsPositiveLinearMap.monotone fun _ hu ↦ net.adjOp_nonneg hu
  have hle : |x| ≤ net.adjOp |x| := by
    conv_lhs => rw [← hx]
    exact sup_le (hmono (le_abs_self x)) (map_neg net.adjOp x ▸ hmono (neg_le_abs x))
  have habs : net.adjOp |x| = |x| :=
    (eq_of_nonneg_of_le_of_norm_eq (abs_nonneg x) hle
      (net.norm_adjOp_eq_of_nonneg (abs_nonneg x)).symm).symm
  have h2pos : (2 : ℝ) • x⁺ = |x| + x := by
    ext e
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.coeFn_add, Pi.add_apply,
      lp.abs_apply, posPart_def]
    change 2 * max (x e) 0 = |x e| + x e
    rcases le_total (x e) 0 with h | h <;> simp [abs_of_nonpos, abs_of_nonneg, h]; ring
  have hpos : net.adjOp x⁺ = x⁺ := by
    refine smul_right_injective net.EdgeL1 (by norm_num : (2 : ℝ) ≠ 0) ?_
    change (2 : ℝ) • net.adjOp x⁺ = (2 : ℝ) • x⁺
    rw [← net.adjOp.map_smul, h2pos, net.adjOp.map_add, habs, hx]
  refine ⟨hpos, ?_⟩
  have hneg_eq : x⁻ = x⁺ - x := by
    ext e
    simp only [lp.coeFn_sub, Pi.sub_apply, lp.posPart_apply, lp.negPart_apply]
    rcases le_total (x e) 0 with h | h <;> simp [h]
  rw [hneg_eq, map_sub, hpos, hx]

private lemma pos_of_nonneg_ne_zero_adjOp_fix (hconn : net.graph.IsStronglyConnected)
    {u : net.EdgeL1} (hu0 : 0 ≤ u) (hune : u ≠ 0) (hufix : net.adjOp u = u) :
    ∀ e : net.Edge, 0 < u e := by
  have hirr := (net.isStronglyConnected_iff_isIrreducible_adjOp).mp hconn
  let S : Set net.Edge := {e | u e ≠ 0}
  have hinv : ∀ x ∈ coordIdeal S, net.adjOp x ∈ coordIdeal S :=
    (net.coordIdeal_adjOp_invariant_iff).mpr fun k hk e hke ↦ by
      have hterm_pos : 0 < net.adjMatrix e k * u k := by
        rw [net.adjMatrix_eq_weight_head, hke]
        exact mul_pos (net.weight_pos_of_eq_tail e) ((hu0 k).lt_of_ne' hk)
      have hle_sum : net.adjMatrix e k * u k ≤ u e := by
        conv_rhs => rw [← hufix]
        rw [adjOp_apply]
        exact (net.summable_adjMatrix_mul u e).le_tsum k
          fun j _ ↦ mul_nonneg (net.adjMatrix_nonneg e j) (hu0 j)
      exact (hterm_pos.trans_le hle_sum).ne'
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    exact hune (by ext e; exact not_not.mp fun hne ↦ eq_empty_iff_forall_notMem.mp hemp e hne)
  have hne_bot : coordIdeal S ≠ ⊥ := by
    rw [ne_eq, coordIdeal_eq_bot_iff]
    exact hSne.ne_empty
  have huniv : S = Set.univ := coordIdeal_eq_top_iff.mp <|
    (hirr.2 (coordIdeal S) (isClosed_coordIdeal S) (isLatticeIdeal_coordIdeal S) hinv).resolve_left
      hne_bot
  intro e
  have he : e ∈ S := by rw [huniv]; trivial
  exact (hu0 e).lt_of_ne' he

/-- Keicher's positive fixed-space theorem on `ℓ¹(E)`: if `net.graph` is strongly connected and
`net.adjOp` admits a nonzero fixed vector in `ℓ¹(E)`, then the fixed space `{x | adjOp x = x}` is
one-dimensional and spanned by a normalized strictly positive fixed vector `w₀`. -/
theorem fixedSpace_adjOp_dim_one_and_pos (hconn : net.graph.IsStronglyConnected)
    (hex : ∃ w : net.EdgeL1, w ≠ 0 ∧ net.adjOp w = w) :
    ∃ w₀ : net.EdgeL1,
      (∀ e : net.Edge, 0 < w₀ e) ∧ ‖w₀‖ = 1 ∧ net.adjOp w₀ = w₀ ∧
      ∀ x : net.EdgeL1, net.adjOp x = x ↔ ∃ c : ℝ, x = c • w₀ := by
  obtain ⟨w, hw_ne, hw_fix⟩ := hex
  obtain ⟨hw_pos_fix, hw_neg_fix⟩ := net.adjOp_posPart_and_negPart_of_fix hw_fix
  obtain ⟨u, hu0, hune, hufix⟩ : ∃ u : net.EdgeL1, 0 ≤ u ∧ u ≠ 0 ∧ net.adjOp u = u := by
    by_cases hp : w⁺ = 0
    · refine ⟨w⁻, negPart_nonneg w, fun hn ↦ hw_ne ?_, hw_neg_fix⟩
      rw [← posPart_sub_negPart w, hp, hn, sub_zero]
    · exact ⟨w⁺, posPart_nonneg w, hp, hw_pos_fix⟩
  have hu_pos : ∀ e : net.Edge, 0 < u e := net.pos_of_nonneg_ne_zero_adjOp_fix hconn hu0 hune hufix
  have hunorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hune
  let w₀ : net.EdgeL1 := ‖u‖⁻¹ • u
  have hw₀_pos : ∀ e : net.Edge, 0 < w₀ e := fun e ↦ mul_pos (inv_pos.mpr hunorm_pos) (hu_pos e)
  have hw₀_norm : ‖w₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hunorm_pos.le),
      inv_mul_cancel₀ hunorm_pos.ne']
  have hw₀_fix : net.adjOp w₀ = w₀ := by dsimp [w₀]; rw [map_smul, hufix]
  refine ⟨w₀, hw₀_pos, hw₀_norm, hw₀_fix, fun x ↦ ⟨fun hx ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩⟩
  · obtain ⟨e₀⟩ := (inferInstance : Nonempty net.Edge)
    let c : ℝ := x e₀ / w₀ e₀
    let z : net.EdgeL1 := x - c • w₀
    have hz_fix : net.adjOp z = z := by dsimp [z]; rw [map_sub, map_smul, hx, hw₀_fix]
    have hze₀ : z e₀ = 0 := by
      change x e₀ - (x e₀ / w₀ e₀) * w₀ e₀ = 0
      rw [div_mul_cancel₀ _ (hw₀_pos e₀).ne', sub_self]
    obtain ⟨hzp_fix, hzn_fix⟩ := net.adjOp_posPart_and_negPart_of_fix hz_fix
    have hzp_zero : z⁺ = 0 := by_contra fun hzp_ne ↦ by
      have hpos := net.pos_of_nonneg_ne_zero_adjOp_fix hconn (posPart_nonneg z) hzp_ne hzp_fix e₀
      simp [lp.posPart_apply, hze₀] at hpos
    have hzn_zero : z⁻ = 0 := by_contra fun hzn_ne ↦ by
      have hpos := net.pos_of_nonneg_ne_zero_adjOp_fix hconn (negPart_nonneg z) hzn_ne hzn_fix e₀
      simp [lp.negPart_apply, hze₀] at hpos
    have hz0 : z = 0 := by rw [← posPart_sub_negPart z, hzp_zero, hzn_zero, sub_zero]
    exact ⟨c, sub_eq_zero.mp hz0⟩
  · rw [hc, map_smul, hw₀_fix]

end BufferedNetwork

end Papers.arxiv_2404_14090

end
