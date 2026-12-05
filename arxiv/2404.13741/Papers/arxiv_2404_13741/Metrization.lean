module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastián Barría, "Hyperspaces of the
   double arrow", arXiv:2404.13741, https://arxiv.org/abs/2404.13741. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_13741.Defs
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.Metrizable.Urysohn

/-!
# Section 5: A Metrization Theorem (`arXiv:2404.13741v1`)

This module formalizes Section 5 (`\section{A metrization theorem} \label{metri}`) of
Sebastián Barría, *Hyperspaces of the double arrow* (`arXiv:2404.13741v1`):

- Slice neighborhoods $U_n[s] = \{y \in X : (s, y) \in U_n\}$ (`sliceRight`) and
  $U_n'[x] = \{s \in X : (s, x) \in U_n\}$ (`sliceLeft`), together with the closure-inclusion
  chain $\overline{U_{n+1}[s]} \subseteq U_n[s]$ from lines 348–353 and its left-slice dual
  $\overline{U_{n+1}'[x]} \subseteq U_n'[x]$.
- Normal-space decreasing open approximation `exists_open_seq_closure_subset_of_isClosed_isGδ`
  constructing open sets $U_n$ with $C \subseteq U_n \subseteq \overline{U_n} \subseteq U_{n-1}$
  and $C = \bigcap_{n \in \mathbb{N}} \overline{U_n} = \bigcap_{n \in \mathbb{N}} U_n$
  (lines 348–349).
- **Claim 5.2 right-slice discrepancy & left-slice repair** (lines 348–363; see
  `README.md#formalization-notes`):
  Under Proposition 5.1's hypotheses ($\pi_1|_C$ surjective, $\pi_2$-fibers singletons), the
  literal right-slice assertions $\bigcap_{n \in \mathbb{N}} \overline{U_n[s]} = \{x\}$ and
  $\exists n \in \mathbb{N},\, x \in U_n[s] \subseteq V$ fail without first-coordinate
  uniqueness, as refuted on the Cantor shift graph (`shiftGraph_refutes_claim52_sliceRight`,
  `not_claim52_sliceRight_of_prop51`). `exists_sliceRight_subset_of_isOpen` records the right-slice
  statement under the extra hypothesis `(huniq : ∀ z : X, (s, z) ∈ C → z = x)`, while the sharp
  left-slice repair (`exists_sliceLeft_subset_of_isOpen` and compact rectangular cover
  `exists_finset_open_prod_cover_of_isCompact`) proves **Proposition 5.1 (`\label{met}`)** under
  its exact published hypotheses.
- **Proposition 5.1 (`\label{met}`)** (`metrizableSpace_of_isGδ_homeomorph_prod`,
  `metrizableSpace_of_isGδ_homeomorph_prod_symm`): if a compact Hausdorff space $X$ admits a
  $G_\delta$-subset $C \subseteq X \times X$ homeomorphic to $X$ such that for every $x \in X$
  there are $a \in C$ and a unique $b \in C$ with $x = \pi_1(a) = \pi_2(b)$ (or symmetrically
  unique $a \in C$ with $\pi_1(a) = x$ and some $b \in C$ with $\pi_2(b) = x$), then $X$ is
  second-countable and metrizable (lines 343–366).
- **Corollary 5.3 (`[\cite{sn45}]`)** (`metrizableSpace_of_isGδ_diagonal`): if the diagonal of a
  compact Hausdorff space $X$ is a $G_\delta$-set, then $X$ is metrizable, deduced directly from
  Proposition 5.1 applied to $C = \mathrm{Set.diagonal}\ X$ (lines 370–372).
-/

public section

namespace Papers.arxiv_2404_13741

open Filter Function Set Topology TopologicalSpace

/-! ### 1. Slice Neighborhoods $U_n[s]$ and Closure Inclusions -/

section Slices

variable {X : Type*}

/-- The right-hand slice $W[s] = \{y \in X : (s, y) \in W\}$ of a subset $W \subseteq X \times X$
at $s \in X$ (Section 5, proof of Proposition 5.1, p. 6). -/
def sliceRight (W : Set (X × X)) (s : X) : Set X :=
  {y : X | (s, y) ∈ W}

lemma sliceRight_def (W : Set (X × X)) (s : X) :
    sliceRight W s = {y : X | (s, y) ∈ W} := by
  rfl

@[simp]
lemma mem_sliceRight_iff {W : Set (X × X)} {s y : X} :
    y ∈ sliceRight W s ↔ (s, y) ∈ W := by
  rfl

lemma sliceRight_eq_preimage (W : Set (X × X)) (s : X) :
    sliceRight W s = Prod.mk s ⁻¹' W := by
  rfl

/-- As noted in the display on lines 350–351 of Section 5,
$W[s] = \pi_2 '' (W \cap (\{s\} \times X))$. -/
theorem sliceRight_eq_image_snd (W : Set (X × X)) (s : X) :
    sliceRight W s = Prod.snd '' (W ∩ ({s} ×ˢ Set.univ)) := by
  ext y
  simp [sliceRight]

theorem sliceRight_mono {W₁ W₂ : Set (X × X)} (h : W₁ ⊆ W₂) (s : X) :
    sliceRight W₁ s ⊆ sliceRight W₂ s :=
  fun _ hy ↦ h hy

/-- The left-hand slice $W'[x] = \{s \in X : (s, x) \in W\}$ of a subset $W \subseteq X \times X$
at $x \in X$. -/
def sliceLeft (W : Set (X × X)) (x : X) : Set X :=
  {s : X | (s, x) ∈ W}

lemma sliceLeft_def (W : Set (X × X)) (x : X) :
    sliceLeft W x = {s : X | (s, x) ∈ W} := by
  rfl

@[simp]
lemma mem_sliceLeft_iff {W : Set (X × X)} {s x : X} :
    s ∈ sliceLeft W x ↔ (s, x) ∈ W := by
  rfl

lemma sliceLeft_eq_preimage (W : Set (X × X)) (x : X) :
    sliceLeft W x = (fun s : X ↦ (s, x)) ⁻¹' W := by
  rfl

theorem sliceLeft_eq_image_fst (W : Set (X × X)) (x : X) :
    sliceLeft W x = Prod.fst '' (W ∩ (Set.univ ×ˢ {x})) := by
  ext s
  simp [sliceLeft]

theorem sliceLeft_mono {W₁ W₂ : Set (X × X)} (h : W₁ ⊆ W₂) (x : X) :
    sliceLeft W₁ x ⊆ sliceLeft W₂ x :=
  fun _ hs ↦ h hs

variable [TopologicalSpace X]

theorem IsOpen.sliceRight {W : Set (X × X)} (hW : IsOpen W) (s : X) :
    IsOpen (sliceRight W s) :=
  hW.preimage (continuous_const.prodMk continuous_id)

theorem IsOpen.sliceLeft {W : Set (X × X)} (hW : IsOpen W) (x : X) :
    IsOpen (sliceLeft W x) :=
  hW.preimage (continuous_id.prodMk continuous_const)

theorem closure_sliceRight_subset (W : Set (X × X)) (s : X) :
    closure (sliceRight W s) ⊆ sliceRight (closure W) s :=
  (continuous_const.prodMk continuous_id).closure_preimage_subset W

theorem closure_sliceLeft_subset (W : Set (X × X)) (x : X) :
    closure (sliceLeft W x) ⊆ sliceLeft (closure W) x :=
  (continuous_id.prodMk continuous_const).closure_preimage_subset W

/-- If $\overline{W_1} \subseteq W_2$ in $X \times X$, then
$\overline{W_1[s]} \subseteq W_2[s]$ for every $s \in X$ (Section 5, lines 349–353). -/
theorem closure_sliceRight_subset_of_closure_subset {W₁ W₂ : Set (X × X)}
    (h : closure W₁ ⊆ W₂) (s : X) :
    closure (sliceRight W₁ s) ⊆ sliceRight W₂ s :=
  (closure_sliceRight_subset W₁ s).trans (sliceRight_mono h s)

/-- If $\overline{W_1} \subseteq W_2$ in $X \times X$, then
$\overline{W_1'[x]} \subseteq W_2'[x]$ for every $x \in X$. -/
theorem closure_sliceLeft_subset_of_closure_subset {W₁ W₂ : Set (X × X)}
    (h : closure W₁ ⊆ W₂) (x : X) :
    closure (sliceLeft W₁ x) ⊆ sliceLeft W₂ x :=
  (closure_sliceLeft_subset W₁ x).trans (sliceLeft_mono h x)

end Slices

/-! ### 2. Decreasing Normal Approximation of a Closed $G_\delta$-Set -/

section NormalApproximation

variable {Y : Type*} [TopologicalSpace Y] [NormalSpace Y]

/-- In a normal space, if $C$ is closed and $W$ is an open neighborhood of $C$, there exists an
open set $U$ with $C \subseteq U \subseteq \overline{U} \subseteq W$ (Section 5, lines 348–349). -/
private lemma exists_isOpen_closure_subset_of_isClosed {C W : Set Y}
    (hC : IsClosed C) (hW : IsOpen W) (hCW : C ⊆ W) :
    ∃ U : Set Y, IsOpen U ∧ C ⊆ U ∧ closure U ⊆ W := by
  have hdisj : Disjoint C Wᶜ := disjoint_compl_right_iff_subset.mpr hCW
  obtain ⟨U, V, hUo, hVo, hCU, hWcV, hUV⟩ := normal_separation hC hW.isClosed_compl hdisj
  refine ⟨U, hUo, hCU, ?_⟩
  have hclU : closure U ⊆ Vᶜ :=
    (hUV.closure_left hVo).subset_compl_right
  exact hclU.trans (compl_subset_comm.mp hWcV)

/-- If $C$ is a closed $G_\delta$-set in a normal space $Y$, there exists a sequence of open sets
$U_n$ such that $C \subseteq U_n$, $\overline{U_{n+1}} \subseteq U_n$,
$\bigcap_{n \in \mathbb{N}} \overline{U_n} = C$, and $\bigcap_{n \in \mathbb{N}} U_n = C$
(Section 5, proof of Proposition 5.1, lines 348–349). -/
theorem exists_open_seq_closure_subset_of_isClosed_isGδ {C : Set Y}
    (hC_closed : IsClosed C) (hC_gδ : IsGδ C) :
    ∃ U : ℕ → Set Y,
      (∀ n, IsOpen (U n)) ∧
      (∀ n, C ⊆ U n) ∧
      (∀ n, closure (U (n + 1)) ⊆ U n) ∧
      (⋂ n, closure (U n)) = C ∧
      (⋂ n, U n) = C := by
  obtain ⟨f, hf_open, hCf⟩ := isGδ_iff_eq_iInter_nat.mp hC_gδ
  let G : ℕ → Set Y := fun n ↦ ⋂ k ∈ Finset.Iic n, f k
  have hG_open : ∀ n, IsOpen (G n) := fun n ↦
    isOpen_biInter_finset fun k _ ↦ hf_open k
  have hCG : ∀ n, C ⊆ G n := by
    intro n x hx
    rw [hCf] at hx
    exact mem_iInter₂.mpr fun k _ ↦ mem_iInter.mp hx k
  let step : {W : Set Y // IsOpen W ∧ C ⊆ W} → {W : Set Y // IsOpen W ∧ C ⊆ W} := fun W ↦
    ⟨Classical.choose (exists_isOpen_closure_subset_of_isClosed hC_closed W.2.1 W.2.2),
      (Classical.choose_spec (exists_isOpen_closure_subset_of_isClosed hC_closed W.2.1 W.2.2)).1,
      (Classical.choose_spec
        (exists_isOpen_closure_subset_of_isClosed hC_closed W.2.1 W.2.2)).2.1⟩
  have hstep_cl : ∀ W : {W : Set Y // IsOpen W ∧ C ⊆ W}, closure (step W).1 ⊆ W.1 := fun W ↦
    (Classical.choose_spec (exists_isOpen_closure_subset_of_isClosed hC_closed W.2.1 W.2.2)).2.2
  let Uaux : ℕ → {W : Set Y // IsOpen W ∧ C ⊆ W} := fun n ↦
    Nat.recOn n ⟨G 0, hG_open 0, hCG 0⟩ fun k Wk ↦
      step ⟨Wk.1 ∩ G (k + 1), Wk.2.1.inter (hG_open (k + 1)), subset_inter Wk.2.2 (hCG (k + 1))⟩
  let U : ℕ → Set Y := fun n ↦ (Uaux n).1
  have hU_open : ∀ n, IsOpen (U n) := fun n ↦ (Uaux n).2.1
  have hCU : ∀ n, C ⊆ U n := fun n ↦ (Uaux n).2.2
  have hU_cl : ∀ n, closure (U (n + 1)) ⊆ U n ∩ G (n + 1) := fun n ↦
    hstep_cl ⟨(Uaux n).1 ∩ G (n + 1), (Uaux n).2.1.inter (hG_open (n + 1)),
      subset_inter (Uaux n).2.2 (hCG (n + 1))⟩
  have hU_cl_sub : ∀ n, closure (U (n + 1)) ⊆ U n := fun n ↦
    (hU_cl n).trans inter_subset_left
  have hU_sub_G : ∀ n, U n ⊆ G n := by
    intro n
    cases n with
    | zero => exact Subset.rfl
    | succ k => exact subset_closure.trans ((hU_cl k).trans inter_subset_right)
  have hU_sub_f : ∀ n, U n ⊆ f n := fun n ↦
    (hU_sub_G n).trans (iInter₂_subset n (Finset.mem_Iic.mpr le_rfl))
  have hiInter_U : (⋂ n, U n) = C := by
    refine Subset.antisymm ?_ (subset_iInter hCU)
    rw [hCf]
    exact iInter_mono hU_sub_f
  have hiInter_cl : (⋂ n, closure (U n)) = C := by
    refine Subset.antisymm ?_ (subset_iInter fun n ↦ (hCU n).trans subset_closure)
    rw [← hiInter_U]
    intro x hx
    exact mem_iInter.mpr fun n ↦ hU_cl_sub n (mem_iInter.mp hx (n + 1))
  exact ⟨U, hU_open, hCU, hU_cl_sub, hiInter_cl, hiInter_U⟩

end NormalApproximation

/-! ### 3. Claim 5.2: Slice Neighborhood Basis at Unique Fiber Points -/

section Claim52

variable {X : Type*} [TopologicalSpace X]

/-- If $C = \bigcap_{n \in \mathbb{N}} U_n$, $\overline{U_{n+1}} \subseteq U_n$, $(s, x) \in C$,
and $x$ is the unique point of $X$ with $(s, x) \in C$, then
$\bigcap_{n \in \mathbb{N}} \overline{U_n[s]} = \{x\}$
(Section 5, proof of Claim 5.2, line 360). -/
theorem iInter_closure_sliceRight_eq_singleton {C : Set (X × X)} {U : ℕ → Set (X × X)}
    (hCU : ∀ n, C ⊆ U n) (hcl : ∀ n, closure (U (n + 1)) ⊆ U n)
    (hiInter : (⋂ n, U n) = C) {s x : X} (hsx : (s, x) ∈ C)
    (huniq : ∀ z : X, (s, z) ∈ C → z = x) :
    (⋂ n, closure (sliceRight (U n) s)) = {x} := by
  ext z
  simp only [mem_iInter, mem_singleton_iff]
  constructor
  · intro hz
    have hzC : (s, z) ∈ C := by
      rw [← hiInter, mem_iInter]
      intro n
      exact closure_sliceRight_subset_of_closure_subset (hcl n) s (hz (n + 1))
    exact huniq z hzC
  · rintro rfl n
    exact subset_closure (hCU n hsx)

/-- Dual fiber intersection: if $C = \bigcap_{n \in \mathbb{N}} U_n$,
$\overline{U_{n+1}} \subseteq U_n$, $(s, x) \in C$, and $s$ is the unique point of $X$ with
$(s, x) \in C$, then $\bigcap_{n \in \mathbb{N}} \overline{U_n'[x]} = \{s\}$. -/
theorem iInter_closure_sliceLeft_eq_singleton {C : Set (X × X)} {U : ℕ → Set (X × X)}
    (hCU : ∀ n, C ⊆ U n) (hcl : ∀ n, closure (U (n + 1)) ⊆ U n)
    (hiInter : (⋂ n, U n) = C) {s x : X} (hsx : (s, x) ∈ C)
    (huniq : ∀ z : X, (z, x) ∈ C → z = s) :
    (⋂ n, closure (sliceLeft (U n) x)) = {s} := by
  ext z
  simp only [mem_iInter, mem_singleton_iff]
  constructor
  · intro hz
    have hzC : (z, x) ∈ C := by
      rw [← hiInter, mem_iInter]
      intro n
      exact closure_sliceLeft_subset_of_closure_subset (hcl n) x (hz (n + 1))
    exact huniq z hzC
  · rintro rfl n
    exact subset_closure (hCU n hsx)

/-- **Claim 5.2** (right-slice form, under added first-coordinate uniqueness; Section 5,
lines 355–361; see `README.md#formalization-notes`): in a compact space $X$, if
$C = \bigcap_{n \in \mathbb{N}} U_n$
with $C \subseteq U_n$ and $\overline{U_{n+1}} \subseteq U_n$, and $(s, x) \in C$ is the unique
point of $C$ with **first** coordinate $s$ (`huniq`), then for every open neighborhood $V$ of $x$
there exists $n \in \mathbb{N}$ such that $x \in U_n[s] \subseteq V$. Note that Proposition 5.1
assumes second-coordinate uniqueness instead, so without `huniq` literal right-slice Claim 5.2 is
refuted by `shiftGraph_refutes_claim52_sliceRight` and `not_claim52_sliceRight_of_prop51`. -/
theorem exists_sliceRight_subset_of_isOpen [CompactSpace X]
    {C : Set (X × X)} {U : ℕ → Set (X × X)}
    (hCU : ∀ n, C ⊆ U n) (hcl : ∀ n, closure (U (n + 1)) ⊆ U n)
    (hiInter : (⋂ n, U n) = C) {s x : X} (hsx : (s, x) ∈ C)
    (huniq : ∀ z : X, (s, z) ∈ C → z = x) {V : Set X} (hVo : IsOpen V) (hxV : x ∈ V) :
    ∃ n : ℕ, x ∈ sliceRight (U n) s ∧ sliceRight (U n) s ⊆ V := by
  by_contra! hnot
  have hnot_sub : ∀ n : ℕ, ¬ (sliceRight (U n) s ⊆ V) := fun n ↦
    hnot n (hCU n hsx)
  let K : ℕ → Set X := fun n ↦ closure (sliceRight (U n) s) \ V
  have hK_dec : ∀ n : ℕ, K (n + 1) ⊆ K n := fun n z hz ↦
    ⟨(closure_sliceRight_subset_of_closure_subset (hcl n) s).trans subset_closure hz.1, hz.2⟩
  have hK_ne : ∀ n : ℕ, (K n).Nonempty := by
    intro n
    obtain ⟨z, hzU, hzV⟩ := not_subset.mp (hnot_sub n)
    exact ⟨z, subset_closure hzU, hzV⟩
  have hK_closed : ∀ n : ℕ, IsClosed (K n) := fun _ ↦ isClosed_closure.sdiff hVo
  have hK_comp : IsCompact (K 0) := (hK_closed 0).isCompact
  obtain ⟨L, hL⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      K hK_dec hK_ne hK_comp hK_closed
  have hL_inter : L ∈ ⋂ n, closure (sliceRight (U n) s) :=
    mem_iInter.mpr fun n ↦ (mem_iInter.mp hL n).1
  rw [iInter_closure_sliceRight_eq_singleton hCU hcl hiInter hsx huniq, mem_singleton_iff]
    at hL_inter
  exact (mem_iInter.mp hL 0).2 (hL_inter ▸ hxV)

/-- **Left-slice form of Claim 5.2**: in a compact space $X$, if
$C = \bigcap_{n \in \mathbb{N}} U_n$ with $C \subseteq U_n$ and
$\overline{U_{n+1}} \subseteq U_n$, and $(s, x) \in C$ is the unique point of $C$ with **second**
coordinate $x$ (matching Proposition 5.1's hypothesis), then for every open neighborhood $V$ of
$s$ there exists $n \in \mathbb{N}$ such that $s \in U_n'[x] \subseteq V$. -/
theorem exists_sliceLeft_subset_of_isOpen [CompactSpace X]
    {C : Set (X × X)} {U : ℕ → Set (X × X)}
    (hCU : ∀ n, C ⊆ U n) (hcl : ∀ n, closure (U (n + 1)) ⊆ U n)
    (hiInter : (⋂ n, U n) = C) {s x : X} (hsx : (s, x) ∈ C)
    (huniq : ∀ z : X, (z, x) ∈ C → z = s) {V : Set X} (hVo : IsOpen V) (hsV : s ∈ V) :
    ∃ n : ℕ, s ∈ sliceLeft (U n) x ∧ sliceLeft (U n) x ⊆ V := by
  by_contra! hnot
  have hnot_sub : ∀ n : ℕ, ¬ (sliceLeft (U n) x ⊆ V) := fun n ↦
    hnot n (hCU n hsx)
  let K : ℕ → Set X := fun n ↦ closure (sliceLeft (U n) x) \ V
  have hK_dec : ∀ n : ℕ, K (n + 1) ⊆ K n := fun n z hz ↦
    ⟨(closure_sliceLeft_subset_of_closure_subset (hcl n) x).trans subset_closure hz.1, hz.2⟩
  have hK_ne : ∀ n : ℕ, (K n).Nonempty := by
    intro n
    obtain ⟨z, hzU, hzV⟩ := not_subset.mp (hnot_sub n)
    exact ⟨z, subset_closure hzU, hzV⟩
  have hK_closed : ∀ n : ℕ, IsClosed (K n) := fun _ ↦ isClosed_closure.sdiff hVo
  have hK_comp : IsCompact (K 0) := (hK_closed 0).isCompact
  obtain ⟨L, hL⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      K hK_dec hK_ne hK_comp hK_closed
  have hL_inter : L ∈ ⋂ n, closure (sliceLeft (U n) x) :=
    mem_iInter.mpr fun n ↦ (mem_iInter.mp hL n).1
  rw [iInter_closure_sliceLeft_eq_singleton hCU hcl hiInter hsx huniq, mem_singleton_iff]
    at hL_inter
  exact (mem_iInter.mp hL 0).2 (hL_inter ▸ hsV)

end Claim52

section Claim52Counterexample

private def cantorShift (y : ℕ → Bool) : ℕ → Bool :=
  fun k ↦ y (k + 1)

private def cantorCons (b : Bool) (x : ℕ → Bool) : ℕ → Bool
  | 0 => b
  | k + 1 => x k

private lemma continuous_cantorShift : Continuous cantorShift :=
  continuous_pi fun k ↦ continuous_apply (k + 1)

private def cantorShiftGraph : Set ((ℕ → Bool) × (ℕ → Bool)) :=
  {p | cantorShift p.2 = p.1}

/-- Concrete Cantor-space counterexample refuting the literal right-slice **Claim 5.2** and
the claim $\bigcap_{n \in \mathbb{N}} \overline{U_n[s]} = \{x\}$ (`main.tex:348–361`) under the
exact hypotheses of **Proposition 5.1 (`\label{met}`)** (`main.tex:344`): on the compact
Hausdorff Cantor space $X = \mathbb{N} \to \mathrm{Bool}$ and the shift graph
$C = \{(\sigma(y), y) : y \in X\} \subseteq X \times X$, there exist $(s, x) \in C$ and an open
neighborhood $V$ of $x$ together with an open sequence $(U_n)$ from
`exists_open_seq_closure_subset_of_isClosed_isGδ`, yet for **every** such sequence $(U_n)$,
$\bigcap_{n \in \mathbb{N}} \overline{U_n[s]} \ne \{x\}$ and
$\neg \exists n \in \mathbb{N},\, U_n[s] \subseteq V$. -/
theorem shiftGraph_refutes_claim52_sliceRight :
    ∃ (C : Set ((ℕ → Bool) × (ℕ → Bool))),
      IsGδ C ∧ Nonempty (C ≃ₜ (ℕ → Bool)) ∧
      (∀ x : ℕ → Bool, (∃ a ∈ C, a.1 = x) ∧
        (∃! b : (ℕ → Bool) × (ℕ → Bool), b ∈ C ∧ b.2 = x)) ∧
      ∃ (s x : ℕ → Bool) (V : Set (ℕ → Bool)),
        (s, x) ∈ C ∧ IsOpen V ∧ x ∈ V ∧
        (∃ U : ℕ → Set ((ℕ → Bool) × (ℕ → Bool)),
          (∀ n, IsOpen (U n)) ∧ (∀ n, C ⊆ U n) ∧
          (∀ n, closure (U (n + 1)) ⊆ U n) ∧
          (⋂ n, closure (U n)) = C ∧ (⋂ n, U n) = C) ∧
        (∀ U : ℕ → Set ((ℕ → Bool) × (ℕ → Bool)),
          (∀ n, IsOpen (U n)) → (∀ n, C ⊆ U n) →
          (∀ n, closure (U (n + 1)) ⊆ U n) →
          (⋂ n, closure (U n)) = C → (⋂ n, U n) = C →
          (⋂ n, closure (sliceRight (U n) s)) ≠ {x} ∧
          ¬ ∃ n : ℕ, sliceRight (U n) s ⊆ V) := by
  have hC_eq : cantorShiftGraph =
      ⋂ n : ℕ, {p : (ℕ → Bool) × (ℕ → Bool) | p.2 (n + 1) = p.1 n} := by
    ext p
    simp [cantorShiftGraph, cantorShift, funext_iff]
  have hC_gδ : IsGδ cantorShiftGraph := by
    refine isGδ_iff_eq_iInter_nat.mpr ⟨fun n ↦ {p | p.2 (n + 1) = p.1 n}, fun n ↦ ?_, hC_eq⟩
    change IsOpen ((fun p : (ℕ → Bool) × (ℕ → Bool) ↦ (p.2 (n + 1), p.1 n)) ⁻¹'
      {q : Bool × Bool | q.1 = q.2})
    exact (isOpen_discrete _).preimage (((continuous_apply (n + 1)).comp continuous_snd).prodMk
      ((continuous_apply n).comp continuous_fst))
  have hC_closed : IsClosed cantorShiftGraph :=
    isClosed_eq (continuous_cantorShift.comp continuous_snd) continuous_fst
  let e : cantorShiftGraph ≃ₜ (ℕ → Bool) :=
    { toFun := fun p ↦ p.1.2
      invFun := fun y ↦ ⟨(cantorShift y, y), rfl⟩
      left_inv := fun p ↦ Subtype.ext (Prod.ext p.2 rfl)
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_snd.comp continuous_subtype_val
      continuous_invFun := (continuous_cantorShift.prodMk continuous_id).subtype_mk fun _ ↦ rfl }
  have hproj : ∀ x : ℕ → Bool, (∃ a ∈ cantorShiftGraph, a.1 = x) ∧
      (∃! b : (ℕ → Bool) × (ℕ → Bool), b ∈ cantorShiftGraph ∧ b.2 = x) := fun x ↦ by
    refine ⟨⟨(x, cantorCons false x), rfl, rfl⟩,
      ⟨(cantorShift x, x), ⟨rfl, rfl⟩, fun b ⟨hb1, hb2⟩ ↦ ?_⟩⟩
    exact Prod.ext (hb1.symm.trans (congrArg cantorShift hb2)) hb2
  let s : ℕ → Bool := fun _ ↦ false
  let x : ℕ → Bool := fun _ ↦ false
  let y : ℕ → Bool := cantorCons true x
  let V : Set (ℕ → Bool) := {z | z 0 = false}
  have hV_open : IsOpen V := by
    change IsOpen ((fun z : ℕ → Bool ↦ z 0) ⁻¹' {false})
    exact (isOpen_discrete {false}).preimage (continuous_apply 0)
  have hU_ex := exists_open_seq_closure_subset_of_isClosed_isGδ hC_closed hC_gδ
  refine ⟨cantorShiftGraph, hC_gδ, ⟨e⟩, hproj, s, x, V, rfl, hV_open, rfl, hU_ex, ?_⟩
  intro U _ hCU _ _ _
  have hsy : (s, y) ∈ cantorShiftGraph := rfl
  have hy_ne : y ≠ x := fun h ↦ by
    have h0 : y 0 = x 0 := congrFun h 0
    exact Bool.noConfusion h0
  refine ⟨fun heq ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩
  · have hy_inter : y ∈ ⋂ n, closure (sliceRight (U n) s) :=
      mem_iInter.mpr fun n ↦ subset_closure (hCU n hsy)
    rw [heq, mem_singleton_iff] at hy_inter
    exact hy_ne hy_inter
  · have hyV : y ∈ V := hn (hCU n hsy)
    exact Bool.noConfusion hyV

/-- Public refutation of the literal right-slice **Claim 5.2** (`main.tex:355–357`) under the
exact hypotheses of **Proposition 5.1 (`\label{met}`)** (`main.tex:344`): without first-coordinate
fiber uniqueness, $\exists n \in \mathbb{N},\, x \in U_n[s] \subseteq V$ is false in general. -/
theorem not_claim52_sliceRight_of_prop51 :
    ¬ (∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
        (C : Set (X × X)), IsGδ C → Nonempty (C ≃ₜ X) →
        (∀ x : X, (∃ a ∈ C, a.1 = x) ∧ (∃! b : X × X, b ∈ C ∧ b.2 = x)) →
        ∀ (U : ℕ → Set (X × X)), (∀ n, IsOpen (U n)) → (∀ n, C ⊆ U n) →
          (∀ n, closure (U (n + 1)) ⊆ U n) →
          (⋂ n, closure (U n)) = C → (⋂ n, U n) = C →
          ∀ {s x : X}, (s, x) ∈ C → ∀ {V : Set X}, IsOpen V → x ∈ V →
            ∃ n : ℕ, x ∈ sliceRight (U n) s ∧ sliceRight (U n) s ⊆ V) := by
  intro hAll
  obtain ⟨C, hCgδ, hChom, hproj, s, x, V, hsx, hVo, hxV,
    ⟨U, hUo, hCU, hcl, hiCl, hiU⟩, hRefute⟩ := shiftGraph_refutes_claim52_sliceRight
  obtain ⟨n, -, hnSub⟩ := hAll (ℕ → Bool) C hCgδ hChom hproj U hUo hCU hcl hiCl hiU hsx hVo hxV
  exact (hRefute U hUo hCU hcl hiCl hiU).2 ⟨n, hnSub⟩

end Claim52Counterexample

/-! ### 4. Proposition 5.1 (`\label{met}`) and Corollary 5.3 (`[\cite{sn45}]`) -/

section MetrizationTheorem

variable {X : Type*} [TopologicalSpace X]

/-- Finite rectangular cover of a compact subset $C \subseteq U$ of a product space $X \times X$
by open rectangles $A_i \times B_i \subseteq U$. Used in the left-slice proof of
Proposition 5.1 (Section 5, line 363; see `README.md#formalization-notes`) so covering the
compact graph $C$
witnesses $s \in A_i \subseteq U_n'[a_2]$ directly without the paper's unlinked $\{B_{t,n}\}$. -/
theorem exists_finset_open_prod_cover_of_isCompact {C U : Set (X × X)}
    (hC : IsCompact C) (hU : IsOpen U) (hCU : C ⊆ U) :
    ∃ (k : ℕ) (A B : Fin k → Set X),
      (∀ i, IsOpen (A i)) ∧
      (∀ i, IsOpen (B i)) ∧
      (∀ i, A i ×ˢ B i ⊆ U) ∧
      C ⊆ ⋃ i, A i ×ˢ B i := by
  have hpt : ∀ p : C, ∃ A B : Set X,
      IsOpen A ∧ IsOpen B ∧ p.1.1 ∈ A ∧ p.1.2 ∈ B ∧ A ×ˢ B ⊆ U :=
    fun p ↦ isOpen_prod_iff.mp hU p.1.1 p.1.2 (hCU p.2)
  choose A B hAo hBo hpA hpB hABU using hpt
  have hopen : ∀ p : C, IsOpen (A p ×ˢ B p) := fun p ↦ (hAo p).prod (hBo p)
  have hcov : C ⊆ ⋃ p : C, A p ×ˢ B p := fun x hx ↦
    mem_iUnion.mpr ⟨⟨x, hx⟩, hpA ⟨x, hx⟩, hpB ⟨x, hx⟩⟩
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover (fun p : C ↦ A p ×ˢ B p) hopen hcov
  let e : Fin t.card ≃ t := t.equivFin.symm
  refine ⟨t.card, fun i ↦ A (e i).1, fun i ↦ B (e i).1,
    fun i ↦ hAo (e i).1, fun i ↦ hBo (e i).1, fun i ↦ hABU (e i).1, ?_⟩
  intro x hx
  obtain ⟨p, hpt', hxp⟩ := mem_iUnion₂.mp (ht hx)
  exact mem_iUnion.mpr ⟨e.symm ⟨p, hpt'⟩, by simpa using hxp⟩

/-- Second-countability step in the proof of **Proposition 5.1 (`\label{met}`)**
(Section 5, lines 363–365): if $X$ is a compact Hausdorff space and $C \subseteq X \times X$ is a
$G_\delta$-set homeomorphic to $X$ such that for every $x \in X$ there are $a \in C$ and a unique
$b \in C$ with $x = \pi_1(a) = \pi_2(b)$, then $X$ is second-countable. -/
theorem secondCountableTopology_of_isGδ_homeomorph_prod [CompactSpace X] [T2Space X]
    {C : Set (X × X)} (hC_gδ : IsGδ C) (hC_homeo : Nonempty (C ≃ₜ X))
    (hproj : ∀ x : X, (∃ a ∈ C, a.1 = x) ∧ (∃! b : X × X, b ∈ C ∧ b.2 = x)) :
    SecondCountableTopology X := by
  obtain ⟨e⟩ := hC_homeo
  have : CompactSpace C := e.symm.compactSpace
  have hC_comp : IsCompact C := isCompact_iff_compactSpace.mpr inferInstance
  have hC_closed : IsClosed C := hC_comp.isClosed
  obtain ⟨U, hU_open, hCU, hU_cl, -, hiInter_U⟩ :=
    exists_open_seq_closure_subset_of_isClosed_isGδ hC_closed hC_gδ
  choose k A B hAo hBo hABU hCcov using fun n ↦
    exists_finset_open_prod_cover_of_isCompact hC_comp (hU_open n) (hCU n)
  let ℬ : Set (Set X) := ⋃ n : ℕ, Set.range (A n)
  have hℬ_cnt : ℬ.Countable := countable_iUnion fun n ↦ countable_range (A n)
  have hℬ_basis : IsTopologicalBasis ℬ := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro W hW
      obtain ⟨n, i, rfl⟩ := mem_iUnion.mp hW
      exact hAo n i
    · intro s V hsV hVo
      obtain ⟨⟨a, haC, ha1⟩, -⟩ := hproj s
      have hsx : (s, a.2) ∈ C := by
        rwa [← ha1, Prod.mk.eta]
      have huniq : ∀ z : X, (z, a.2) ∈ C → z = s := by
        intro z hzC
        obtain ⟨-, b, ⟨hbC, hb2⟩, hb_uniq⟩ := hproj a.2
        have h1 : (z, a.2) = b := hb_uniq (z, a.2) ⟨hzC, rfl⟩
        have h2 : (s, a.2) = b := hb_uniq (s, a.2) ⟨hsx, rfl⟩
        exact Prod.ext_iff.mp (h1.trans h2.symm) |>.1
      obtain ⟨n, -, hsliceV⟩ :=
        exists_sliceLeft_subset_of_isOpen hCU hU_cl hiInter_U hsx huniq hVo hsV
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hCcov n hsx)
      refine ⟨A n i, mem_iUnion.mpr ⟨n, mem_range_self i⟩, hi.1, ?_⟩
      refine Subset.trans ?_ hsliceV
      intro z hzA
      exact hABU n i ⟨hzA, hi.2⟩
  exact ⟨⟨ℬ, hℬ_cnt, hℬ_basis.eq_generateFrom⟩⟩

/-- **Proposition 5.1 (`\label{met}`)** (Section 5, p. 6, lines 343–366): let $X$ be a compact
Hausdorff space. If there exists a $G_\delta$-set $C \subseteq X \times X$ homeomorphic to $X$
such that for every $x \in X$ there are $a \in C$ and a unique $b \in C$ with
$x = \pi_1(a) = \pi_2(b)$, then $X$ is metrizable. -/
theorem metrizableSpace_of_isGδ_homeomorph_prod [CompactSpace X] [T2Space X]
    {C : Set (X × X)} (hC_gδ : IsGδ C) (hC_homeo : Nonempty (C ≃ₜ X))
    (hproj : ∀ x : X, (∃ a ∈ C, a.1 = x) ∧ (∃! b : X × X, b ∈ C ∧ b.2 = x)) :
    MetrizableSpace X := by
  have : SecondCountableTopology X :=
    secondCountableTopology_of_isGδ_homeomorph_prod hC_gδ hC_homeo hproj
  exact TopologicalSpace.metrizableSpace_of_t3_secondCountable X

/-- Symmetric version of **Proposition 5.1 (`\label{met}`)** along `sliceRight` ($U_n[s]$):
if $X$ is a compact Hausdorff space and $C \subseteq X \times X$ is a $G_\delta$-set homeomorphic
to $X$ such that for every $x \in X$ there are a unique $a \in C$ with $\pi_1(a) = x$ and some
$b \in C$ with $\pi_2(b) = x$, then $X$ is second-countable. -/
theorem secondCountableTopology_of_isGδ_homeomorph_prod_symm [CompactSpace X] [T2Space X]
    {C : Set (X × X)} (hC_gδ : IsGδ C) (hC_homeo : Nonempty (C ≃ₜ X))
    (hproj : ∀ x : X, (∃! a : X × X, a ∈ C ∧ a.1 = x) ∧ (∃ b ∈ C, b.2 = x)) :
    SecondCountableTopology X := by
  obtain ⟨e⟩ := hC_homeo
  have : CompactSpace C := e.symm.compactSpace
  have hC_comp : IsCompact C := isCompact_iff_compactSpace.mpr inferInstance
  have hC_closed : IsClosed C := hC_comp.isClosed
  obtain ⟨U, hU_open, hCU, hU_cl, -, hiInter_U⟩ :=
    exists_open_seq_closure_subset_of_isClosed_isGδ hC_closed hC_gδ
  choose k A B hAo hBo hABU hCcov using fun n ↦
    exists_finset_open_prod_cover_of_isCompact hC_comp (hU_open n) (hCU n)
  let ℬ : Set (Set X) := ⋃ n : ℕ, Set.range (B n)
  have hℬ_cnt : ℬ.Countable := countable_iUnion fun n ↦ countable_range (B n)
  have hℬ_basis : IsTopologicalBasis ℬ := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro W hW
      obtain ⟨n, i, rfl⟩ := mem_iUnion.mp hW
      exact hBo n i
    · intro x V hxV hVo
      obtain ⟨-, ⟨b, hbC, hb2⟩⟩ := hproj x
      have hsx : (b.1, x) ∈ C := by
        rwa [← hb2, Prod.mk.eta]
      have huniq : ∀ z : X, (b.1, z) ∈ C → z = x := by
        intro z hzC
        obtain ⟨⟨a, ⟨haC, ha1⟩, ha_uniq⟩, -⟩ := hproj b.1
        have h1 : (b.1, z) = a := ha_uniq (b.1, z) ⟨hzC, rfl⟩
        have h2 : (b.1, x) = a := ha_uniq (b.1, x) ⟨hsx, rfl⟩
        exact Prod.ext_iff.mp (h1.trans h2.symm) |>.2
      obtain ⟨n, -, hsliceV⟩ :=
        exists_sliceRight_subset_of_isOpen hCU hU_cl hiInter_U hsx huniq hVo hxV
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hCcov n hsx)
      refine ⟨B n i, mem_iUnion.mpr ⟨n, mem_range_self i⟩, hi.2, ?_⟩
      refine Subset.trans ?_ hsliceV
      intro z hzB
      exact hABU n i ⟨hi.1, hzB⟩
  exact ⟨⟨ℬ, hℬ_cnt, hℬ_basis.eq_generateFrom⟩⟩

/-- Symmetric version of **Proposition 5.1 (`\label{met}`)** along `sliceRight` ($U_n[s]$):
if $X$ is a compact Hausdorff space and $C \subseteq X \times X$ is a $G_\delta$-set homeomorphic
to $X$ such that for every $x \in X$ there are a unique $a \in C$ with $\pi_1(a) = x$ and some
$b \in C$ with $\pi_2(b) = x$, then $X$ is metrizable. -/
theorem metrizableSpace_of_isGδ_homeomorph_prod_symm [CompactSpace X] [T2Space X]
    {C : Set (X × X)} (hC_gδ : IsGδ C) (hC_homeo : Nonempty (C ≃ₜ X))
    (hproj : ∀ x : X, (∃! a : X × X, a ∈ C ∧ a.1 = x) ∧ (∃ b ∈ C, b.2 = x)) :
    MetrizableSpace X := by
  have : SecondCountableTopology X :=
    secondCountableTopology_of_isGδ_homeomorph_prod_symm hC_gδ hC_homeo hproj
  exact TopologicalSpace.metrizableSpace_of_t3_secondCountable X

variable (X) in
/-- The canonical homeomorphism between the diagonal $\Delta_X \subseteq X \times X$ and $X$. -/
def diagonalHomeomorph : Set.diagonal X ≃ₜ X where
  toFun p := p.1.1
  invFun x := ⟨(x, x), rfl⟩
  left_inv p := Subtype.ext (Prod.ext rfl p.2)
  right_inv _ := rfl
  continuous_toFun := continuous_fst.comp continuous_subtype_val
  continuous_invFun := (continuous_id.prodMk continuous_id).subtype_mk fun _ ↦ rfl

/-- **Corollary 5.3 (`[\cite{sn45}]`)** (Section 5, p. 6, lines 370–372): let $X$ be a compact
Hausdorff space. If the diagonal of $X$ is a $G_\delta$-set, then $X$ is metrizable.
Deduced directly from Proposition 5.1 (`metrizableSpace_of_isGδ_homeomorph_prod`) applied to
$C = \mathrm{Set.diagonal}\ X$. -/
theorem metrizableSpace_of_isGδ_diagonal [CompactSpace X] [T2Space X]
    (hdiag : IsGδ (Set.diagonal X)) :
    MetrizableSpace X := by
  refine metrizableSpace_of_isGδ_homeomorph_prod hdiag ⟨diagonalHomeomorph X⟩ fun x ↦ ?_
  refine ⟨⟨(x, x), rfl, rfl⟩, (x, x), ⟨rfl, rfl⟩, ?_⟩
  rintro ⟨b₁, b₂⟩ ⟨hb_diag, hb₂⟩
  change b₁ = b₂ at hb_diag
  dsimp at hb₂
  subst hb₂ hb_diag
  rfl

end MetrizationTheorem

end Papers.arxiv_2404_13741
