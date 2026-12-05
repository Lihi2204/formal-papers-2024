module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aldo Conca, "A note on the 𝑉-invariant",
   arXiv:2401.00022v1, https://arxiv.org/abs/2401.00022v1, DOI: https://doi.org/10.1090/proc/16767.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Ideal.Colon
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Noetherian.Basic

import PaperLib.RingTheory.GradedAlgebra.HomogeneousIdeal
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic

/-!
# The $v$-Invariant and Its Graded Quotient Characterization

Basic definitions and the graded quotient module characterization (`\label{main2}`) from Aldo
Conca's *"A note on the $V$-invariant"* (`arXiv:2401.00022`), proved under standard Lean axioms.

## Main declarations

* `vInvariant`, `exists_homogeneous_colon_eq_of_mem_associatedPrimes`, `vInvariant_spec`,
  `vInvariant_le`, `le_vInvariant`
* `strictlyLargerAssPrimes`, `productLargerAssPrimes`, `isHomogeneous_productLargerAssPrimes`,
  `not_productLargerAssPrimes_le`, `productLargerAssPrimes_le_finset_prod`
* `colonAddSaturation`, `colonAddSaturation_eq_iSup`, `isHomogeneous_colonAddSaturation`
* `colonDeg`, `colonAddSatDeg`, `colonQuotDeg`, `nontrivialInDeg`, `nontrivial_colonQuotDeg_iff`
* `lemma_main2_nonempty`, `lemma_main2`, `lemma_main2_quotient`
-/

public section

namespace Papers.arxiv_2401_00022

/-! ### Private algebraic helpers -/

section PrivateHelpers

variable {R σ : Type*} [CommRing R] [SetLike σ R]

private lemma neg_one_mem_graded_zero [AddSubmonoidClass σ R] {𝒜 : ℕ → σ} [GradedRing 𝒜] :
    (-1 : R) ∈ 𝒜 0 := by
  have hadd : DirectSum.decompose 𝒜 (-1 : R) + DirectSum.decompose 𝒜 (1 : R) = 0 := by
    rw [← DirectSum.decompose_add, neg_add_cancel, DirectSum.decompose_zero]
  have h0 : (DirectSum.decompose 𝒜 (-1 : R) 0 : R) + (DirectSum.decompose 𝒜 (1 : R) 0 : R) = 0 := by
    have h := congr_arg (fun d : DirectSum ℕ (fun i ↦ 𝒜 i) ↦ (d 0 : R)) hadd
    simp only [DirectSum.add_apply, DirectSum.zero_apply, ZeroMemClass.coe_zero] at h; exact h
  rw [DirectSum.decompose_of_mem_same 𝒜 SetLike.GradedOne.one_mem] at h0
  rw [(eq_neg_of_add_eq_zero_left h0).symm]
  exact (DirectSum.decompose 𝒜 (-1 : R) 0).2

private lemma neg_mem_graded [AddSubmonoidClass σ R] {𝒜 : ℕ → σ} [GradedRing 𝒜]
    {w : ℕ} {x : R} (hx : x ∈ 𝒜 w) : -x ∈ 𝒜 w := by
  simpa only [neg_one_mul, zero_add] using SetLike.GradedMul.mul_mem neg_one_mem_graded_zero hx

private lemma finset_prod_le_of_mem {ι : Type*} {s : Finset ι}
    {f : ι → Ideal R} {i : ι} (hi : i ∈ s) : s.prod f ≤ f i := by
  classical
  rw [← Finset.mul_prod_erase s f hi]; exact Ideal.mul_le_left

private lemma exists_mem_le_of_finset_prod_le {ι : Type*} {s : Finset ι}
    {f : ι → Ideal R} {P : Ideal R} (hP : P.IsPrime) (hle : s.prod f ≤ P) :
    ∃ i ∈ s, f i ≤ P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Ideal.one_eq_top] at hle
    exact absurd (top_le_iff.mp hle) hP.ne_top
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha] at hle
    rcases hP.mul_le.mp hle with h | h
    · exact ⟨a, Finset.mem_insert_self a t, h⟩
    · obtain ⟨i, hit, hi⟩ := ih h; exact ⟨i, Finset.mem_insert_of_mem hit, hi⟩

private lemma bot_colon_quotientMk_eq_colon (I : Ideal R) (x : R) :
    (⊥ : Submodule R (R ⧸ I)).colon {Ideal.Quotient.mk I x} = I.colon {x} := by
  ext r
  rw [Submodule.mem_colon_singleton, Submodule.mem_colon_singleton, Submodule.mem_bot]
  change r • Ideal.Quotient.mk I x = 0 ↔ r * x ∈ I
  rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]

private lemma directSum_finset_sum_apply_coe [AddSubmonoidClass σ R] {𝒜 : ℕ → σ} {ι : Type*}
    (s : Finset ι) (g : ι → DirectSum ℕ (fun k ↦ 𝒜 k)) (k : ℕ) :
    ((∑ j ∈ s, g j) k : R) = ∑ j ∈ s, (g j k : R) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => simp only [Finset.sum_insert ha, DirectSum.add_apply, ← ih]; rfl

private lemma decompose_mul_of_mem_graded [AddSubmonoidClass σ R] {𝒜 : ℕ → σ} [GradedRing 𝒜]
    {i u : ℕ} {q x : R} (hq : q ∈ 𝒜 i) :
    (DirectSum.decompose 𝒜 (q * x) (i + u) : R) = q * (DirectSum.decompose 𝒜 x u : R) := by
  classical
  conv_lhs =>
    rw [← DirectSum.sum_support_decompose 𝒜 x, Finset.mul_sum, DirectSum.decompose_sum]
  rw [directSum_finset_sum_apply_coe]
  have hne : ∀ j, j ≠ u →
      (DirectSum.decompose 𝒜 (q * (DirectSum.decompose 𝒜 x j : R)) (i + u) : R) = 0 :=
    fun j hju ↦ DirectSum.decompose_of_mem_ne 𝒜
      (SetLike.GradedMul.mul_mem hq (DirectSum.decompose 𝒜 x j).2)
      (fun h ↦ hju (Nat.add_left_cancel h))
  by_cases hu : u ∈ (DirectSum.decompose 𝒜 x).support
  · rw [Finset.sum_eq_single u (fun j _ hju ↦ hne j hju) (fun h ↦ absurd hu h)]
    exact DirectSum.decompose_of_mem_same 𝒜
      (SetLike.GradedMul.mul_mem hq (DirectSum.decompose 𝒜 x u).2)
  · have h0 : DirectSum.decompose 𝒜 x u = 0 := DFinsupp.notMem_support_iff.mp hu
    simp only [h0, ZeroMemClass.coe_zero, mul_zero]
    exact Finset.sum_eq_zero fun j hj ↦ hne j (fun h ↦ hu (h ▸ hj))

private lemma ideal_pow_mono_left {I J : Ideal R} (h : I ≤ J) (m : ℕ) : I ^ m ≤ J ^ m := by
  induction m with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ]; exact Ideal.mul_mono ih h

end PrivateHelpers

/-! ### The $v$-invariant -/

section VInvariant

variable {R σ : Type*} [CommRing R] [SetLike σ R]

/-- The $v$-invariant $v_P(I)$ of an ideal $I$ at a prime $P$ with respect to an
$\mathbb{N}$-grading `𝒜`, defined as the smallest degree $u \in \mathbb{N}$ such that
$P = I : f$ for some $f \in \mathcal{A}_u$. -/
noncomputable def vInvariant (𝒜 : ℕ → σ) (I P : Ideal R) : ℕ :=
  sInf { u : ℕ | ∃ f ∈ 𝒜 u, P = I.colon {f} }

/-- Definitional unfolding of `vInvariant`. -/
theorem vInvariant_def (𝒜 : ℕ → σ) (I P : Ideal R) :
    vInvariant 𝒜 I P = sInf { u : ℕ | ∃ f ∈ 𝒜 u, P = I.colon {f} } := by rfl

/-- Over a Noetherian $\mathbb{N}$-graded commutative ring, every associated prime
$P \in \mathrm{Ass}(R/I)$ of a homogeneous ideal $I$ is of the form $I : f$ for some homogeneous
element $f \in \mathcal{A}_u$. -/
theorem exists_homogeneous_colon_eq_of_mem_associatedPrimes
    [IsNoetherianRing R] [AddSubmonoidClass σ R] {𝒜 : ℕ → σ} [GradedRing 𝒜]
    {I P : Ideal R} (hI : I.IsHomogeneous 𝒜) (hP : P ∈ associatedPrimes R (R ⧸ I)) :
    ∃ u : ℕ, ∃ f ∈ 𝒜 u, P = I.colon {f} := by
  classical
  obtain ⟨hP_prime, y, hy⟩ := isAssociatedPrime_iff.mp (AssociatedPrimes.mem_iff.mp hP)
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [bot_colon_quotientMk_eq_colon] at hy
  have hP_hom : P.IsHomogeneous 𝒜 := hI.isHomogeneous_of_mem_associatedPrimes_quotient hP
  have hle_comp : ∀ u : ℕ, P ≤ I.colon {(DirectSum.decompose 𝒜 x u : R)} := by
    intro u p hp
    rw [← DirectSum.sum_support_decompose 𝒜 p]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    have hpi_mem : (DirectSum.decompose 𝒜 p i : R) ∈ P := hP_hom.mem_iff.mp hp i
    rw [Submodule.mem_colon_singleton]
    change (DirectSum.decompose 𝒜 p i : R) * (DirectSum.decompose 𝒜 x u : R) ∈ I
    rw [← decompose_mul_of_mem_graded (DirectSum.decompose 𝒜 p i).2]
    rw [hy, Submodule.mem_colon_singleton] at hpi_mem
    exact hI.mem_iff.mp hpi_mem (i + u)
  let S : Finset ℕ := (DirectSum.decompose 𝒜 x).support
  have hprod_le : S.prod (fun u ↦ I.colon {(DirectSum.decompose 𝒜 x u : R)}) ≤ P := by
    intro r hr
    rw [hy, Submodule.mem_colon_singleton]
    change r * x ∈ I
    rw [← DirectSum.sum_support_decompose 𝒜 x, Finset.mul_sum]
    exact Submodule.sum_mem I fun u hu ↦
      Submodule.mem_colon_singleton.mp (finset_prod_le_of_mem hu hr)
  obtain ⟨u, _, hu_le⟩ := exists_mem_le_of_finset_prod_le hP_prime hprod_le
  exact ⟨u, (DirectSum.decompose 𝒜 x u : R), (DirectSum.decompose 𝒜 x u).2,
    le_antisymm (hle_comp u) hu_le⟩

/-- The $v$-invariant $v_P(I)$ is realized by a homogeneous element $f \in \mathcal{A}_{v_P(I)}$
satisfying $P = I : f$. -/
theorem vInvariant_spec [IsNoetherianRing R] [AddSubmonoidClass σ R] {𝒜 : ℕ → σ} [GradedRing 𝒜]
    {I P : Ideal R} (hI : I.IsHomogeneous 𝒜) (hP : P ∈ associatedPrimes R (R ⧸ I)) :
    ∃ f ∈ 𝒜 (vInvariant 𝒜 I P), P = I.colon {f} := by
  have hne : { u : ℕ | ∃ f ∈ 𝒜 u, P = I.colon {f} }.Nonempty :=
    exists_homogeneous_colon_eq_of_mem_associatedPrimes hI hP
  exact Nat.sInf_mem hne

/-- Upper bound for `vInvariant`: if $f \in \mathcal{A}_u$ satisfies $P = I : f$, then
$v_P(I) \le u$. -/
theorem vInvariant_le {𝒜 : ℕ → σ} {I P : Ideal R} {u : ℕ} {f : R}
    (hf : f ∈ 𝒜 u) (hP : P = I.colon {f}) :
    vInvariant 𝒜 I P ≤ u :=
  Nat.sInf_le ⟨f, hf, hP⟩

/-- Lower bound for `vInvariant`: if no homogeneous element of degree strictly below $w$ satisfies
$P = I : f$, then $w \le v_P(I)$. -/
theorem le_vInvariant [IsNoetherianRing R] [AddSubmonoidClass σ R] {𝒜 : ℕ → σ} [GradedRing 𝒜]
    {I P : Ideal R} {w : ℕ} (hI : I.IsHomogeneous 𝒜) (hP : P ∈ associatedPrimes R (R ⧸ I))
    (h : ∀ u < w, ∀ f ∈ 𝒜 u, P ≠ I.colon {f}) :
    w ≤ vInvariant 𝒜 I P := by
  obtain ⟨f, hf, hPf⟩ := vInvariant_spec hI hP
  by_contra hlt
  exact h (vInvariant 𝒜 I P) (Nat.lt_of_not_ge hlt) f hf hPf

end VInvariant

/-! ### Strictly larger associated primes and their product -/

section LargerAssPrimes

variable {R σ : Type*} [CommRing R]

/-- The set $X_P = \{ P_1 \in \mathrm{Ass}(R/I) \mid P \subsetneq P_1 \}$ of associated primes of
$R/I$ strictly containing $P$. -/
def strictlyLargerAssPrimes (I P : Ideal R) : Set (Ideal R) :=
  { P₁ ∈ associatedPrimes R (R ⧸ I) | P < P₁ }

/-- Definitional unfolding of `strictlyLargerAssPrimes`. -/
theorem strictlyLargerAssPrimes_def (I P : Ideal R) :
    strictlyLargerAssPrimes I P = { P₁ ∈ associatedPrimes R (R ⧸ I) | P < P₁ } := by rfl

/-- Membership characterization for `strictlyLargerAssPrimes`. -/
@[simp]
theorem mem_strictlyLargerAssPrimes_iff {I P P₁ : Ideal R} :
    P₁ ∈ strictlyLargerAssPrimes I P ↔ P₁ ∈ associatedPrimes R (R ⧸ I) ∧ P < P₁ := by rfl

/-- Over a Noetherian ring, $X_P$ is finite. -/
theorem strictlyLargerAssPrimes_finite [IsNoetherianRing R] (I P : Ideal R) :
    (strictlyLargerAssPrimes I P).Finite :=
  (associatedPrimes.finite R (R ⧸ I)).subset fun _ h ↦ h.1

/-- The product $Q$ of the primes in $X_P$, with the convention $Q = R = \top$ when $X_P$ is empty
(or infinite). -/
noncomputable def productLargerAssPrimes (I P : Ideal R) : Ideal R := by
  classical
  exact if h : (strictlyLargerAssPrimes I P).Finite then h.toFinset.prod id else ⊤

/-- When $X_P$ is finite, `productLargerAssPrimes I P` equals the finite product of all ideals in
$X_P$. -/
theorem productLargerAssPrimes_eq_finset_prod {I P : Ideal R}
    (h : (strictlyLargerAssPrimes I P).Finite) :
    productLargerAssPrimes I P = h.toFinset.prod id := by
  classical
  change (if h' : (strictlyLargerAssPrimes I P).Finite then h'.toFinset.prod id else ⊤) = _
  split_ifs; rfl

/-- When $X_P = \emptyset$, `productLargerAssPrimes I P = ⊤` ($Q = R$). -/
theorem productLargerAssPrimes_eq_top_of_empty {I P : Ideal R}
    (h : strictlyLargerAssPrimes I P = ∅) :
    productLargerAssPrimes I P = ⊤ := by
  have hfin : (strictlyLargerAssPrimes I P).Finite := by rw [h]; exact Set.finite_empty
  rw [productLargerAssPrimes_eq_finset_prod hfin]
  have hempty : hfin.toFinset = ∅ := by ext J; simp [h]
  rw [hempty, Finset.prod_empty, Ideal.one_eq_top]

/-- Over a Noetherian graded ring, if $I$ is homogeneous then $Q = \prod_{P_1 \in X_P} P_1$ is
homogeneous. -/
theorem isHomogeneous_productLargerAssPrimes [IsNoetherianRing R]
    [SetLike σ R] [AddSubmonoidClass σ R] {𝒜 : ℕ → σ} [GradedRing 𝒜]
    {I P : Ideal R} (hI : I.IsHomogeneous 𝒜) :
    (productLargerAssPrimes I P).IsHomogeneous 𝒜 := by
  classical
  have hfin := strictlyLargerAssPrimes_finite I P
  rw [productLargerAssPrimes_eq_finset_prod hfin]
  suffices ∀ S : Finset (Ideal R), (∀ P₁ ∈ S, P₁.IsHomogeneous 𝒜) →
      (S.prod id).IsHomogeneous 𝒜 by
    exact this hfin.toFinset fun P₁ hP₁ ↦
      hI.isHomogeneous_of_mem_associatedPrimes_quotient
        (mem_strictlyLargerAssPrimes_iff.mp (hfin.mem_toFinset.mp hP₁)).1
  intro S hS
  induction S using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Ideal.one_eq_top]; exact Ideal.IsHomogeneous.top 𝒜
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    exact (hS a (Finset.mem_insert_self a t)).mul
      (ih fun b hb ↦ hS b (Finset.mem_insert_of_mem hb))

/-- For a prime ideal $P$ over a Noetherian ring, the product $Q$ of the associated primes strictly
containing $P$ is never contained in $P$. -/
theorem not_productLargerAssPrimes_le [IsNoetherianRing R] {I P : Ideal R} (hP : P.IsPrime) :
    ¬ productLargerAssPrimes I P ≤ P := by
  classical
  have hfin := strictlyLargerAssPrimes_finite I P
  rw [productLargerAssPrimes_eq_finset_prod hfin]
  intro hle
  obtain ⟨P₁, hP₁_mem, hP₁_le⟩ := exists_mem_le_of_finset_prod_le hP hle
  exact not_lt_of_ge hP₁_le
    (mem_strictlyLargerAssPrimes_iff.mp (hfin.mem_toFinset.mp hP₁_mem)).2

/-- If a finite set $S$ of ideals is contained in $X_P$, then $Q \le \prod_{P_1 \in S} P_1$. -/
theorem productLargerAssPrimes_le_finset_prod [IsNoetherianRing R] {I P : Ideal R}
    {S : Finset (Ideal R)} (hS : (S : Set (Ideal R)) ⊆ strictlyLargerAssPrimes I P) :
    productLargerAssPrimes I P ≤ S.prod id := by
  classical
  have hfin := strictlyLargerAssPrimes_finite I P
  rw [productLargerAssPrimes_eq_finset_prod hfin]
  have hsub : S ⊆ hfin.toFinset := fun P₁ hP₁ ↦ hfin.mem_toFinset.mpr (hS hP₁)
  rw [← Finset.prod_sdiff hsub]
  exact Ideal.mul_le_right

end LargerAssPrimes

/-! ### The ideal $I : (P + Q^\infty)$ -/

section ColonAddSaturation

variable {R σ : Type*} [CommRing R]

/-- The ideal $I : (P + Q^\infty) = (I : P) \cap (I : Q^\infty)$. -/
def colonAddSaturation (I P Q : Ideal R) : Ideal R :=
  I.colon (P : Set R) ⊓ I.idealSaturation Q

/-- Definitional unfolding of `colonAddSaturation`. -/
theorem colonAddSaturation_def (I P Q : Ideal R) :
    colonAddSaturation I P Q = I.colon (P : Set R) ⊓ I.idealSaturation Q := by rfl

/-- Membership characterization for `colonAddSaturation`. -/
@[simp]
theorem mem_colonAddSaturation_iff {I P Q : Ideal R} {x : R} :
    x ∈ colonAddSaturation I P Q ↔
      x ∈ I.colon (P : Set R) ∧ ∃ m : ℕ, x ∈ I.colon ((Q ^ m : Ideal R) : Set R) := by
  rw [colonAddSaturation_def, Submodule.mem_inf, Ideal.mem_idealSaturation_iff]

/-- Expression of $I : (P + Q^\infty)$ as the ascending union
$\bigcup_{m \in \mathbb{N}} I : (P + Q^m)$. -/
theorem colonAddSaturation_eq_iSup (I P Q : Ideal R) :
    colonAddSaturation I P Q = ⨆ m : ℕ, I.colon ((P ⊔ Q ^ m : Ideal R) : Set R) := by
  have hmono : Monotone fun m : ℕ ↦ I.colon ((P ⊔ Q ^ m : Ideal R) : Set R) := fun _ _ hmn ↦
    Submodule.colon_mono le_rfl (sup_le_sup_left (Ideal.pow_le_pow_right hmn) P)
  have hcolon_sup : ∀ m : ℕ,
      I.colon ((P ⊔ Q ^ m : Ideal R) : Set R) =
        I.colon (P : Set R) ⊓ I.colon ((Q ^ m : Ideal R) : Set R) := by
    intro m; ext x; simp only [Submodule.mem_inf, Submodule.mem_colon]
    refine ⟨fun hx ↦ ⟨fun p hp ↦ hx p (Ideal.mem_sup_left hp),
      fun q hq ↦ hx q (Ideal.mem_sup_right hq)⟩, fun ⟨hP, hQ⟩ s hs ↦ ?_⟩
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hs
    rw [smul_add]; exact I.add_mem (hP p hp) (hQ q hq)
  ext x
  rw [mem_colonAddSaturation_iff, Submodule.mem_iSup_of_directed _ hmono.directed_le]
  simp only [hcolon_sup, Submodule.mem_inf]
  exact ⟨fun ⟨hP, m, hQ⟩ ↦ ⟨m, hP, hQ⟩, fun ⟨m, hP, hQ⟩ ↦ ⟨hP, m, hQ⟩⟩

/-- $I : (P + Q^\infty) \le I : P$. -/
theorem colonAddSaturation_le_colon (I P Q : Ideal R) :
    colonAddSaturation I P Q ≤ I.colon (P : Set R) := by
  rw [colonAddSaturation_def]; exact inf_le_left

/-- $I \le I : (P + Q^\infty)$. -/
theorem le_colonAddSaturation (I P Q : Ideal R) :
    I ≤ colonAddSaturation I P Q := by
  rw [colonAddSaturation_def]; exact le_inf Ideal.le_colon (Ideal.le_idealSaturation I Q)

/-- If $I$, $P$, and $Q$ are homogeneous, then $I : (P + Q^\infty)$ is homogeneous. -/
theorem isHomogeneous_colonAddSaturation [SetLike σ R] [AddSubmonoidClass σ R]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] {I P Q : Ideal R}
    (hI : I.IsHomogeneous 𝒜) (hP : P.IsHomogeneous 𝒜) (hQ : Q.IsHomogeneous 𝒜) :
    (colonAddSaturation I P Q).IsHomogeneous 𝒜 := by
  rw [colonAddSaturation_def]; exact (hI.colon hP).inf (hI.idealSaturation hQ)

end ColonAddSaturation

/-! ### Graded quotient module degree-$w$ pieces and characterization of $v_P(I)$ -/

section MainLemma

variable {R σ : Type*} [CommRing R] [SetLike σ R]

private def idealDeg [AddSubmonoidClass σ R] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    (J : Ideal R) (w : ℕ) : AddSubgroup R where
  carrier := { x : R | x ∈ J ∧ x ∈ 𝒜 w }
  zero_mem' := ⟨Submodule.zero_mem _, zero_mem _⟩
  add_mem' hx hy := ⟨Submodule.add_mem _ hx.1 hy.1, add_mem hx.2 hy.2⟩
  neg_mem' hx := ⟨Submodule.neg_mem _ hx.1, neg_mem_graded hx.2⟩

/-- The degree-$w$ additive subgroup $(I : P)_w$ of the colon ideal $I : P$. -/
def colonDeg [AddSubmonoidClass σ R] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    (I P : Ideal R) (w : ℕ) : AddSubgroup R :=
  idealDeg 𝒜 (I.colon (P : Set R)) w

/-- Membership characterization for `colonDeg`. -/
@[simp]
theorem mem_colonDeg_iff [AddSubmonoidClass σ R] {𝒜 : ℕ → σ} [GradedRing 𝒜]
    {I P : Ideal R} {w : ℕ} {x : R} :
    x ∈ colonDeg 𝒜 I P w ↔ x ∈ I.colon (P : Set R) ∧ x ∈ 𝒜 w := by rfl

/-- The degree-$w$ additive subgroup $(I : (P + Q^\infty))_w$. -/
def colonAddSatDeg [AddSubmonoidClass σ R] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    (I P Q : Ideal R) (w : ℕ) : AddSubgroup R :=
  idealDeg 𝒜 (colonAddSaturation I P Q) w

/-- Membership characterization for `colonAddSatDeg`. -/
@[simp]
theorem mem_colonAddSatDeg_iff [AddSubmonoidClass σ R] {𝒜 : ℕ → σ} [GradedRing 𝒜]
    {I P Q : Ideal R} {w : ℕ} {x : R} :
    x ∈ colonAddSatDeg 𝒜 I P Q w ↔ x ∈ colonAddSaturation I P Q ∧ x ∈ 𝒜 w := by rfl

/-- Inclusion of degree-$w$ components $(I : (P + Q^\infty))_w \le (I : P)_w$. -/
theorem colonAddSatDeg_le_colonDeg [AddSubmonoidClass σ R] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    (I P Q : Ideal R) (w : ℕ) :
    colonAddSatDeg 𝒜 I P Q w ≤ colonDeg 𝒜 I P w := fun _ hx ↦
  ⟨colonAddSaturation_le_colon I P Q hx.1, hx.2⟩

/-- The degree-$w$ component $((I : P) / (I : (P + Q^\infty)))_w$ as an additive group quotient. -/
abbrev colonQuotDeg [AddSubmonoidClass σ R] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    (I P Q : Ideal R) (w : ℕ) :=
  colonDeg 𝒜 I P w ⧸ (colonAddSatDeg 𝒜 I P Q w).addSubgroupOf (colonDeg 𝒜 I P w)

/-- Predicate asserting that the graded quotient $(I : P) / (I : (P + Q^\infty))$ does not vanish
in degree $w$. -/
def nontrivialInDeg (𝒜 : ℕ → σ) (I P Q : Ideal R) (w : ℕ) : Prop :=
  ∃ g ∈ 𝒜 w, g ∈ I.colon (P : Set R) ∧ g ∉ colonAddSaturation I P Q

/-- Definitional unfolding of `nontrivialInDeg`. -/
theorem nontrivialInDeg_def (𝒜 : ℕ → σ) (I P Q : Ideal R) (w : ℕ) :
    nontrivialInDeg 𝒜 I P Q w =
      (∃ g ∈ 𝒜 w, g ∈ I.colon (P : Set R) ∧ g ∉ colonAddSaturation I P Q) := by rfl

/-- Equivalence characterization of `nontrivialInDeg`. -/
@[simp]
theorem nontrivialInDeg_iff {𝒜 : ℕ → σ} {I P Q : Ideal R} {w : ℕ} :
    nontrivialInDeg 𝒜 I P Q w ↔
      ∃ g ∈ 𝒜 w, g ∈ I.colon (P : Set R) ∧ g ∉ colonAddSaturation I P Q := by rfl

/-- Nontriviality of the degree-$w$ quotient piece `colonQuotDeg` is equivalent to
`nontrivialInDeg`. -/
theorem nontrivial_colonQuotDeg_iff [AddSubmonoidClass σ R] {𝒜 : ℕ → σ} [GradedRing 𝒜]
    {I P Q : Ideal R} {w : ℕ} :
    Nontrivial (colonQuotDeg 𝒜 I P Q w) ↔ nontrivialInDeg 𝒜 I P Q w := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := exists_ne (0 : colonQuotDeg 𝒜 I P Q w)
    obtain ⟨⟨g, hg_col, hg_deg⟩, rfl⟩ := QuotientAddGroup.mk_surjective x
    refine ⟨g, hg_deg, hg_col, fun hsat ↦ hx ?_⟩
    rw [QuotientAddGroup.eq_zero_iff]; exact ⟨hsat, hg_deg⟩
  · rintro ⟨g, hg_deg, hg_col, hnsat⟩
    refine ⟨⟨QuotientAddGroup.mk ⟨g, hg_col, hg_deg⟩, 0, fun heq ↦ ?_⟩⟩
    rw [QuotientAddGroup.eq_zero_iff] at heq; exact hnsat heq.1

private lemma not_mem_colonAddSaturation_of_colon_eq [IsNoetherianRing R]
    {I P : Ideal R} {f : R} (hP : P.IsPrime) (hf : P = I.colon {f}) :
    f ∈ I.colon (P : Set R) ∧ f ∉ colonAddSaturation I P (productLargerAssPrimes I P) := by
  refine ⟨Submodule.mem_colon.mpr fun p hp ↦ ?_, fun hsat ↦ ?_⟩
  · have hpf : p * f ∈ I := Submodule.mem_colon_singleton.mp (hf ▸ SetLike.mem_coe.mp hp)
    change f * p ∈ I; rwa [mul_comm]
  · obtain ⟨_, m, hm⟩ := mem_colonAddSaturation_iff.mp hsat
    have hQm_le : productLargerAssPrimes I P ^ m ≤ P := fun q hq ↦ by
      rw [hf, Submodule.mem_colon_singleton]
      have hfq : f * q ∈ I := Submodule.mem_colon.mp hm q hq
      change q * f ∈ I; rwa [mul_comm]
    exact not_productLargerAssPrimes_le hP (hP.le_of_pow_le hQm_le)

private lemma colon_eq_of_mem_colon_not_mem_colonAddSaturation [IsNoetherianRing R]
    {I P : Ideal R} {g : R}
    (hg_col : g ∈ I.colon (P : Set R))
    (hg_nsat : g ∉ colonAddSaturation I P (productLargerAssPrimes I P)) :
    P = I.colon {g} := by
  classical
  have hP_le : P ≤ I.colon {g} := fun p hp ↦ by
    rw [Submodule.mem_colon_singleton]
    have hgp : g * p ∈ I := Submodule.mem_colon.mp hg_col p hp
    change p * g ∈ I; rwa [mul_comm]
  by_contra hne
  have hP_lt : P < I.colon {g} := lt_of_le_of_ne hP_le hne
  let ψ : R →ₗ[R] R ⧸ I :=
    { toFun := fun r ↦ Ideal.Quotient.mk I (r * g)
      map_add' := fun r s ↦ by rw [add_mul, map_add]
      map_smul' := fun r s ↦ by
        simp only [smul_eq_mul, RingHom.id_apply, mul_assoc, map_mul, Algebra.smul_def,
          Ideal.Quotient.algebraMap_eq] }
  have hker : I.colon {g} ≤ LinearMap.ker ψ := fun r hr ↦
    LinearMap.mem_ker.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr (Submodule.mem_colon_singleton.mp hr))
  let φ : R ⧸ (I.colon {g}) →ₗ[R] R ⧸ I := Submodule.liftQ (I.colon {g}) ψ hker
  have hφ_inj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro y hy
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Submodule.mem_colon_singleton.mpr (Ideal.Quotient.eq_zero_iff_mem.mp hy))
  have hass_sub_X : associatedPrimes R (R ⧸ (I.colon {g})) ⊆ strictlyLargerAssPrimes I P := by
    intro P₁ hP₁
    refine ⟨associatedPrimes.subset_of_injective hφ_inj hP₁, lt_of_lt_of_le hP_lt fun r hr ↦ ?_⟩
    refine (AssociatedPrimes.mem_iff.mp hP₁).annihilator_le (Submodule.mem_annihilator.mpr ?_)
    intro y _
    obtain ⟨r', rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right r' _ hr
  have hfin_g := associatedPrimes.finite R (R ⧸ (I.colon {g}))
  let Q₁ : Ideal R := hfin_g.toFinset.prod id
  have hQ_le_Q₁ : productLargerAssPrimes I P ≤ Q₁ :=
    productLargerAssPrimes_le_finset_prod fun P₁ hP₁ ↦ hass_sub_X (hfin_g.mem_toFinset.mp hP₁)
  have hQ₁_le_rad : Q₁ ≤ (I.colon {g}).radical := by
    rw [← Ideal.sInf_minimalPrimes]
    refine le_sInf fun P₁ hP₁ ↦ finset_prod_le_of_mem (hfin_g.mem_toFinset.mpr ?_)
    exact Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes
      R (R ⧸ (I.colon {g})) (by rwa [Ideal.annihilator_quotient])
  have hsat_top : (I.colon {g}).idealSaturation Q₁ = ⊤ :=
    (Ideal.idealSaturation_eq_top_iff_le_radical_of_fg (IsNoetherian.noetherian Q₁)).mpr hQ₁_le_rad
  obtain ⟨m, hm⟩ := Ideal.mem_idealSaturation_iff.mp
    (hsat_top.symm ▸ Submodule.mem_top : (1 : R) ∈ (I.colon {g}).idealSaturation Q₁)
  have hQm_le : productLargerAssPrimes I P ^ m ≤ I.colon {g} :=
    (ideal_pow_mono_left hQ_le_Q₁ m).trans fun q hq ↦ by
      simpa only [one_smul] using Submodule.mem_colon.mp hm q hq
  refine hg_nsat (mem_colonAddSaturation_iff.mpr ⟨hg_col, m, Submodule.mem_colon.mpr fun q hq ↦ ?_⟩)
  have hqg : q * g ∈ I := Submodule.mem_colon_singleton.mp (hQm_le hq)
  change g * q ∈ I; rwa [mul_comm]

/-- Nonemptiness of the set of degrees in which $(I : P) / (I : (P + Q^\infty))$ does not vanish
for $P \in \mathrm{Ass}(R/I)$ and $Q = \prod_{P_1 \in X_P} P_1$. -/
theorem lemma_main2_nonempty [IsNoetherianRing R] [AddSubmonoidClass σ R]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] {I P : Ideal R}
    (hI : I.IsHomogeneous 𝒜) (hP : P ∈ associatedPrimes R (R ⧸ I)) :
    { w : ℕ | ∃ g ∈ 𝒜 w, g ∈ I.colon (P : Set R) ∧
        g ∉ colonAddSaturation I P (productLargerAssPrimes I P) }.Nonempty := by
  obtain ⟨f, hf_deg, hf_eq⟩ := vInvariant_spec hI hP
  obtain ⟨hf_col, hf_nsat⟩ :=
    not_mem_colonAddSaturation_of_colon_eq (AssociatedPrimes.mem_iff.mp hP).isPrime hf_eq
  exact ⟨vInvariant 𝒜 I P, f, hf_deg, hf_col, hf_nsat⟩

/-- Conca's characterization of the $v$-invariant (`\label{main2}`): for $P \in \mathrm{Ass}(R/I)$
and $Q = \prod_{P_1 \in X_P} P_1$, $v_P(I)$ is the smallest $w \in \mathbb{N}$ such that
$(I : P) / (I : (P + Q^\infty))$ does not vanish in degree $w$. -/
theorem lemma_main2 [IsNoetherianRing R] [AddSubmonoidClass σ R]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] {I P : Ideal R}
    (hI : I.IsHomogeneous 𝒜) (hP : P ∈ associatedPrimes R (R ⧸ I)) :
    vInvariant 𝒜 I P =
      sInf { w : ℕ | ∃ g ∈ 𝒜 w, g ∈ I.colon (P : Set R) ∧
        g ∉ colonAddSaturation I P (productLargerAssPrimes I P) } := by
  apply le_antisymm
  · obtain ⟨g, hg_deg, hg_col, hg_nsat⟩ := Nat.sInf_mem (lemma_main2_nonempty hI hP)
    exact vInvariant_le hg_deg (colon_eq_of_mem_colon_not_mem_colonAddSaturation hg_col hg_nsat)
  · obtain ⟨f, hf_deg, hf_eq⟩ := vInvariant_spec hI hP
    obtain ⟨hf_col, hf_nsat⟩ :=
      not_mem_colonAddSaturation_of_colon_eq (AssociatedPrimes.mem_iff.mp hP).isPrime hf_eq
    exact Nat.sInf_le ⟨f, hf_deg, hf_col, hf_nsat⟩

/-- Quotient-module form of Conca's characterization (`\label{main2}`): $v_P(I)$ is the smallest
$w \in \mathbb{N}$ such that the degree-$w$ quotient piece `colonQuotDeg` is nontrivial. -/
theorem lemma_main2_quotient [IsNoetherianRing R] [AddSubmonoidClass σ R]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] {I P : Ideal R}
    (hI : I.IsHomogeneous 𝒜) (hP : P ∈ associatedPrimes R (R ⧸ I)) :
    vInvariant 𝒜 I P =
      sInf { w : ℕ | Nontrivial (colonQuotDeg 𝒜 I P (productLargerAssPrimes I P) w) } := by
  rw [lemma_main2 hI hP]
  congr 1; ext w
  simp only [Set.mem_ofPred_eq, nontrivial_colonQuotDeg_iff, nontrivialInDeg_iff]

end MainLemma

end Papers.arxiv_2401_00022
