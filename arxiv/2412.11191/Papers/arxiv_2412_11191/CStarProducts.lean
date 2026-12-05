module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damian Głodkowski, Piotr Koszmider,
   "Products of C*-algebras that do not embed into the Calkin algebra", arXiv:2412.11191,
   https://arxiv.org/abs/2412.11191, DOI: https://doi.org/10.4064/fm250516-22-9. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fredholm.CalkinAlgebra
public import PaperLib.Analysis.OperatorAlgebraClassification.CompactStabilization
public import PaperLib.SetTheory.Cardinal.IdealSaturation
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.CStarAlgebra.lpSpace
public import Mathlib.Analysis.CStarAlgebra.Projection
public import Mathlib.Order.Ideal
public import TauCeti.Analysis.CStarAlgebra.Multiplier.Basic
public import TauCeti.Analysis.CStarAlgebra.Quotient
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

/-!
# Products, Reduced Products, and Coronas of Stabilizations of $C^*$-Algebras

Formalizes Section 2.2 ("Products, reduced products and coronas") and Section 4 reduction
embeddings of Damian Głodkowski and Piotr Koszmider, *Products of C*-algebras that do not embed into
the Calkin algebra* (`arXiv:2412.11191`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2412_11191.c0`: the commutative $C^*$-algebra $c_0(I)$ of complex functions on
  `I` vanishing at infinity with respect to the discrete topology.
- `Papers.arxiv_2412_11191.reducedIdeal`: the closed two-sided ideal
  $\bigoplus_{\mathcal{I}} \mathcal{A}_n$ inside $\prod_{n \in \mathbb{N}} \mathcal{A}_n$
  (`lp A ⊤`), used with `Order.Ideal.finiteIdeal ℕ` for the ideal of finite subsets of
  $\mathbb{N}$.
- `Papers.arxiv_2412_11191.CoronaAlgebra`: the corona algebra
  $\mathcal{Q}(\mathcal{A}) = \mathcal{M}(\mathcal{A}) / \mathcal{A}$.
- `Papers.arxiv_2412_11191.projLe`, `Papers.arxiv_2412_11191.c0Proj`,
  `Papers.arxiv_2412_11191.chiNat`, `Papers.arxiv_2412_11191.chiFun`: projections, their
  standard poset order $p \le q \iff qp = p$, and indicator projections in $(c_0(I))^{\mathbb{N}}$.
- `Papers.arxiv_2412_11191.exists_almostDisjoint_continuum`,
  `Papers.arxiv_2412_11191.exists_emb_c0Continuum_linftyModC0`, and
  `Papers.arxiv_2412_11191.exists_emb_c0Continuum_calkin`: almost disjoint family of infinite
  subsets of $\mathbb{N}$ of cardinality $2^{\aleph_0}$ and the resulting embeddings of
  $c_0(2^{\aleph_0})$ into $\ell_\infty / c_0$ and into the Calkin algebra
  $\mathcal{Q}(\ell_2)$.
- `Papers.arxiv_2412_11191.exists_emb_c0ContinuumProd_reducedProduct`: reduction embedding of
  $(c_0(2^{\aleph_0}))^{\mathbb{N}}$ into $\prod_{n \in \mathbb{N}} \mathcal{A}_n /
  \bigoplus_{\mathcal{I}} \mathcal{A}_n$ when each $\mathcal{A}_n$ admits $2^{\aleph_0}$ pairwise
  orthogonal projections and $\wp(\mathbb{N}) / \mathcal{I}$ is infinite.
- `Papers.arxiv_2412_11191.diagMultiplier` and
  `Papers.arxiv_2412_11191.exists_emb_seqModFin_coronaStabilization`: diagonal multiplier
  embedding $I_\infty : \mathcal{A}^{\mathbb{N}} \to \mathcal{M}(\mathcal{A} \otimes
  \mathcal{K}(\ell_2))$ and induced embedding $\mathcal{A}^{\mathbb{N}} / \bigoplus_{\mathrm{Fin}}
  \mathcal{A} \hookrightarrow \mathcal{Q}(\mathcal{A} \otimes \mathcal{K}(\ell_2))$.
-/

@[expose] public section

open Filter Topology
open scoped CStarAlgebra ENNReal NNReal MultiplierAlgebra ZeroAtInfty

namespace Papers.arxiv_2412_11191

/-! ### Carriers: $c_0(I)$, Reduced Products, and Corona Algebras -/

section Carriers

/-- The commutative $C^*$-algebra $c_0(I)$ of complex-valued functions on `I` vanishing at
infinity with respect to the discrete topology on `I`. -/
abbrev c0 (I : Type*) : Type _ :=
  @ZeroAtInftyContinuousMap I ℂ ⊥ _ _

/-- The algebraic two-sided ideal of sequences in $\prod_{n \in \mathbb{N}} \mathcal{A}_n$
whose support belongs to `I : Order.Ideal (Set ℕ)`. -/
noncomputable def reducedRawIdeal (A : ℕ → Type*) [∀ n, NonUnitalCStarAlgebra (A n)]
    (I : Order.Ideal (Set ℕ)) : TwoSidedIdeal (lp A ⊤) :=
  TwoSidedIdeal.mk'
    {a : lp A ⊤ | {n : ℕ | a n ≠ 0} ∈ I}
    (by
      obtain ⟨s, hs⟩ := I.nonempty
      simpa using I.lower (Set.empty_subset s) hs)
    (fun {a b} ha hb ↦ by
      obtain ⟨u, hu, hsu, htu⟩ := I.directed _ ha _ hb
      refine I.lower (fun n hn ↦ ?_) hu
      simp only [Set.mem_ofPred_eq, lp.coeFn_add, Pi.add_apply, ne_eq] at hn
      by_cases ha0 : a n = 0
      · simp only [ha0, zero_add] at hn; exact htu hn
      · exact hsu ha0)
    (fun {a} ha ↦ by simpa using ha)
    (fun {x a} ha ↦ I.lower
      (fun n hn ↦ by
        simp only [Set.mem_ofPred_eq, lp.infty_coeFn_mul, Pi.mul_apply, ne_eq] at hn
        intro ha0; simp [ha0] at hn)
      ha)
    (fun {a x} ha ↦ I.lower
      (fun n hn ↦ by
        simp only [Set.mem_ofPred_eq, lp.infty_coeFn_mul, Pi.mul_apply, ne_eq] at hn
        intro ha0; simp [ha0] at hn)
      ha)

@[simp]
lemma mem_reducedRawIdeal_iff {A : ℕ → Type*} [∀ n, NonUnitalCStarAlgebra (A n)]
    {I : Order.Ideal (Set ℕ)} {a : lp A ⊤} :
    a ∈ reducedRawIdeal A I ↔ {n : ℕ | a n ≠ 0} ∈ I := by
  rw [reducedRawIdeal, TwoSidedIdeal.mem_mk']
  rfl

/-- The closed two-sided ideal $\bigoplus_{\mathcal{I}} \mathcal{A}_n$ in
$\prod_{n \in \mathbb{N}} \mathcal{A}_n$, defined as the norm closure of sequences with support
in `I`. -/
noncomputable def reducedIdeal (A : ℕ → Type*) [∀ n, NonUnitalCStarAlgebra (A n)]
    (I : Order.Ideal (Set ℕ)) : TwoSidedIdeal (lp A ⊤) :=
  (reducedRawIdeal A I).topologicalClosure

/-- `reducedIdeal A I` is norm-closed in `lp A ⊤`. -/
instance isClosed_reducedIdeal (A : ℕ → Type*) [∀ n, NonUnitalCStarAlgebra (A n)]
    (I : Order.Ideal (Set ℕ)) : IsClosed (reducedIdeal A I : Set (lp A ⊤)) :=
  (reducedRawIdeal A I).isClosed_topologicalClosure

lemma mem_reducedIdeal_iff {A : ℕ → Type*} [∀ n, NonUnitalCStarAlgebra (A n)]
    {I : Order.Ideal (Set ℕ)} {a : lp A ⊤} :
    a ∈ reducedIdeal A I ↔ a ∈ closure {b : lp A ⊤ | {n : ℕ | b n ≠ 0} ∈ I} := by
  rw [reducedIdeal, TwoSidedIdeal.mem_topologicalClosure]
  have hset : (reducedRawIdeal A I : Set (lp A ⊤)) = {b : lp A ⊤ | {n : ℕ | b n ≠ 0} ∈ I} := by
    ext x
    exact mem_reducedRawIdeal_iff
  rw [hset]

/-- The canonical image of a $C^*$-algebra `A` inside its multiplier algebra `𝓜(ℂ, A)`, bundled
as a two-sided ideal. -/
noncomputable def coronaIdeal (A : Type*) [NonUnitalCStarAlgebra A] : TwoSidedIdeal 𝓜(ℂ, A) :=
  TwoSidedIdeal.mk'
    (Set.range (DoubleCentralizer.coe ℂ : A → 𝓜(ℂ, A)))
    ⟨0, DoubleCentralizer.coe_zero⟩
    (by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, DoubleCentralizer.coe_add a b⟩)
    (by rintro _ ⟨a, rfl⟩; exact ⟨-a, DoubleCentralizer.coe_neg a⟩)
    (by rintro m _ ⟨a, rfl⟩; exact ⟨m.fst a, (DoubleCentralizer.mul_coe_eq_coe_fst m a).symm⟩)
    (by rintro _ m ⟨a, rfl⟩; exact ⟨m.snd a, (DoubleCentralizer.coe_mul_eq_coe_snd a m).symm⟩)

@[simp]
lemma mem_coronaIdeal_iff {A : Type*} [NonUnitalCStarAlgebra A] {m : 𝓜(ℂ, A)} :
    m ∈ coronaIdeal A ↔ ∃ a : A, (a : 𝓜(ℂ, A)) = m :=
  TwoSidedIdeal.mem_mk' (Set.range (DoubleCentralizer.coe ℂ : A → 𝓜(ℂ, A))) _ _ _ _ _ m

/-- The ideal `coronaIdeal A` is closed in `𝓜(ℂ, A)`. -/
instance isClosed_coronaIdeal (A : Type*) [NonUnitalCStarAlgebra A] :
    IsClosed (coronaIdeal A : Set 𝓜(ℂ, A)) := by
  have heq : (coronaIdeal A : Set 𝓜(ℂ, A)) =
      Set.range (DoubleCentralizer.coeHom (𝕜 := ℂ) (A := A)) := by
    ext m; simp [DoubleCentralizer.coeHom_apply]
  rw [heq]
  exact (DoubleCentralizer.coeHom (𝕜 := ℂ)).isClosed_setRange

/-- The corona $C^*$-algebra $\mathcal{Q}(\mathcal{A}) = \mathcal{M}(\mathcal{A}) / \mathcal{A}$.
-/
abbrev CoronaAlgebra (A : Type*) [NonUnitalCStarAlgebra A] : Type _ :=
  𝓜(ℂ, A) ⧸ coronaIdeal A

end Carriers

/-! ### Projections, Poset Order, and Indicator Projections in $(c_0(I))^{\mathbb{N}}$ -/

section Projections

/-- Standard projection ordering $p \le q \iff q p = p$ on a non-unital ring. -/
def projLe {A : Type*} [NonUnitalRing A] (p q : A) : Prop :=
  q * p = p

lemma projLe_iff_le {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {p q : A} (hp : IsStarProjection p) (hq : IsStarProjection q) :
    projLe p q ↔ p ≤ q :=
  (hp.le_iff_mul_eq_right hq).symm

/-- Pairwise orthogonality of star projections: $p, q$ are projections with $pq = 0$. -/
def IsOrthogonalProj {A : Type*} [NonUnitalRing A] [StarRing A] (p q : A) : Prop :=
  IsStarProjection p ∧ IsStarProjection q ∧ p * q = 0

lemma isStarProjection_map {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (φ : A →⋆ₙₐ[ℂ] B) {p : A} (hp : IsStarProjection p) : IsStarProjection (φ p) := by
  rw [isStarProjection_iff] at hp ⊢
  exact ⟨by rw [IsIdempotentElem, ← map_mul, hp.1.eq],
    by rw [IsSelfAdjoint, ← map_star, hp.2.star_eq]⟩

lemma projLe_map {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (φ : A →⋆ₙₐ[ℂ] B) {p q : A} (h : projLe p q) : projLe (φ p) (φ q) := by
  rw [projLe, ← map_mul, h]

/-- Single-coordinate projection $e_\alpha \in c_0(I)$ taking value `1` at `α` and `0` elsewhere.
-/
noncomputable def c0Proj {I : Type*} (α : I) : c0 I :=
  let _ : TopologicalSpace I := ⊥
  have : DiscreteTopology I := ⟨rfl⟩
  have : DecidableEq I := Classical.decEq I
  ZeroAtInftyContinuousMap.single α (1 : ℂ)

lemma c0Proj_apply {I : Type*} [DecidableEq I] (α β : I) :
    c0Proj α β = if β = α then 1 else 0 := by
  let _ : TopologicalSpace I := ⊥
  have : DiscreteTopology I := ⟨rfl⟩
  dsimp only [c0Proj]
  convert ZeroAtInftyContinuousMap.single_apply (i := α) (b := (1 : ℂ)) (j := β)

lemma isStarProjection_c0Proj {I : Type*} (α : I) : IsStarProjection (c0Proj α) := by
  classical
  let _ : TopologicalSpace I := ⊥
  rw [isStarProjection_iff]
  refine ⟨?_, ?_⟩
  · ext β; simp [c0Proj_apply]
  · ext β; simp [c0Proj_apply]

lemma c0Proj_mul_c0Proj {I : Type*} {α β : I} (h : α ≠ β) :
    c0Proj α * c0Proj β = 0 := by
  classical
  let _ : TopologicalSpace I := ⊥
  ext γ
  simp only [mul_apply, c0Proj_apply, zero_apply]
  split_ifs with h1 h2
  · exact (h (h1.symm.trans h2)).elim
  · simp
  · simp
  · simp

lemma norm_c0Proj {I : Type*} (α : I) : ‖c0Proj α‖ = 1 := by
  let _ : TopologicalSpace I := ⊥
  have : DiscreteTopology I := ⟨rfl⟩
  dsimp only [c0Proj]
  convert (ZeroAtInftyContinuousMap.norm_single α (1 : ℂ)).trans norm_one

/-- Indicator projection $\chi_{n,\alpha} \in (c_0(I))^{\mathbb{N}}$ supported at `(n, α)`. -/
noncomputable def chiNat {I : Type*} (n : ℕ) (α : I) : lp (fun _ : ℕ => c0 I) ⊤ :=
  ⟨fun m => if m = n then c0Proj α else 0,
    memℓp_infty ⟨1, by
      rintro _ ⟨m, rfl⟩
      dsimp only
      split_ifs <;> simp [norm_c0Proj]⟩⟩

lemma chiNat_apply {I : Type*} (n : ℕ) (α : I) (m : ℕ) :
    chiNat n α m = if m = n then c0Proj α else 0 := rfl

/-- Indicator projection $\chi_\gamma \in (c_0(I))^{\mathbb{N}}$ for a sequence $\gamma : \mathbb{N}
\to I$. -/
noncomputable def chiFun {I : Type*} (γ : ℕ → I) : lp (fun _ : ℕ => c0 I) ⊤ :=
  ⟨fun m => c0Proj (γ m),
    memℓp_infty ⟨1, by rintro _ ⟨m, rfl⟩; simp [norm_c0Proj]⟩⟩

lemma chiFun_apply {I : Type*} (γ : ℕ → I) (m : ℕ) :
    chiFun γ m = c0Proj (γ m) := rfl

lemma isStarProjection_chiNat {I : Type*} (n : ℕ) (α : I) : IsStarProjection (chiNat n α) := by
  rw [isStarProjection_iff]
  refine ⟨?_, ?_⟩
  · ext m
    simp only [lp.infty_coeFn_mul, Pi.mul_apply, chiNat_apply]
    split_ifs with hm
    · exact (isStarProjection_c0Proj α).1.eq
    · simp
  · ext m
    simp only [lp.star_apply, chiNat_apply]
    split_ifs with hm
    · exact (isStarProjection_c0Proj α).2.star_eq
    · simp

lemma isStarProjection_chiFun {I : Type*} (γ : ℕ → I) : IsStarProjection (chiFun γ) := by
  rw [isStarProjection_iff]
  refine ⟨?_, ?_⟩
  · ext m; exact (isStarProjection_c0Proj (γ m)).1.eq
  · ext m; exact (isStarProjection_c0Proj (γ m)).2.star_eq

/-- If $\gamma(n) = \alpha$, then $\chi_{n,\alpha} \le \chi_\gamma$ in the projection order. -/
lemma chiNat_projLe_chiFun {I : Type*} {n : ℕ} {α : I} {γ : ℕ → I} (h : γ n = α) :
    projLe (chiNat n α) (chiFun γ) := by
  ext m
  simp only [lp.infty_coeFn_mul, Pi.mul_apply, chiFun_apply, chiNat_apply]
  split_ifs with hm
  · subst hm; rw [h]; exact (isStarProjection_c0Proj α).1.eq
  · simp

/-- If the graphs of $\gamma_1, \gamma_2 : \mathbb{N} \to I$ are disjoint, then
$\chi_{\gamma_1} \chi_{\gamma_2} = 0$. -/
lemma chiFun_mul_chiFun_eq_zero {I : Type*} {γ₁ γ₂ : ℕ → I}
    (h : Disjoint (Set.range fun n => (n, γ₁ n)) (Set.range fun n => (n, γ₂ n))) :
    chiFun γ₁ * chiFun γ₂ = 0 := by
  ext m
  have hne : γ₁ m ≠ γ₂ m := fun heq ↦
    Set.disjoint_left.mp h ⟨m, rfl⟩ ⟨m, Prod.ext rfl heq.symm⟩
  exact c0Proj_mul_c0Proj hne

end Projections

/-! ### Orthogonal $C^*$-Sums and Embeddings of $c_0(I)$ -/

section OrthogonalSums

private def powSucc {B : Type*} [Mul B] (x : B) : ℕ → B
  | 0 => x
  | k + 1 => powSucc x k * x

private lemma powSucc_add {B : Type*} [Semigroup B] (x : B) (a b : ℕ) :
    powSucc x (a + b + 1) = powSucc x a * powSucc x b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    calc powSucc x (a + (b + 1) + 1)
        = powSucc x (a + b + 1) * x := rfl
      _ = (powSucc x a * powSucc x b) * x := by rw [ih]
      _ = powSucc x a * powSucc x (b + 1) := mul_assoc _ _ _

private lemma star_powSucc {B : Type*} [Semigroup B] [StarMul B] (x : B) (k : ℕ) :
    star (powSucc x k) = powSucc (star x) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [powSucc, star_mul, ih]
    simpa [powSucc] using (powSucc_add (star x) 0 k).symm

private lemma norm_powSucc_le {B : Type*} [NonUnitalSeminormedRing B] (x : B) (k : ℕ) :
    ‖powSucc x k‖ ≤ ‖x‖ ^ (k + 1) := by
  induction k with
  | zero => simp [powSucc]
  | succ k ih =>
    calc ‖powSucc x (k + 1)‖ = ‖powSucc x k * x‖ := rfl
      _ ≤ ‖powSucc x k‖ * ‖x‖ := norm_mul_le _ _
      _ ≤ ‖x‖ ^ (k + 1) * ‖x‖ := mul_le_mul_of_nonneg_right ih (norm_nonneg x)
      _ = ‖x‖ ^ (k + 2) := by ring

private lemma norm_powSucc_two_pow_sub_one {B : Type*} [NonUnitalCStarAlgebra B]
    {w : B} (hw : IsSelfAdjoint w) (m : ℕ) :
    ‖powSucc w (2 ^ m - 1)‖ = ‖w‖ ^ (2 ^ m) := by
  induction m with
  | zero => simp [powSucc]
  | succ m ih =>
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hidx : 2 ^ (m + 1) - 1 = (2 ^ m - 1) + (2 ^ m - 1) + 1 := by
      rw [pow_succ]; omega
    have hpow : powSucc w (2 ^ (m + 1) - 1) =
        star (powSucc w (2 ^ m - 1)) * powSucc w (2 ^ m - 1) := by
      rw [hidx, powSucc_add, star_powSucc, hw.star_eq]
    rw [hpow, CStarRing.norm_star_mul_self, ih, ← pow_add, ← two_mul, ← pow_succ']

private lemma sum_powSucc_of_mul_eq_zero {ι B : Type*} [NonUnitalRing B]
    (s : Finset ι) (w : ι → B) (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → w i * w j = 0) (k : ℕ) :
    powSucc (∑ i ∈ s, w i) k = ∑ i ∈ s, powSucc (w i) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [powSucc, ih, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · rfl
    · intro j hj hji
      have hmul : powSucc (w i) k * w j = 0 := by
        cases k with
        | zero => exact horth i hi j hj hji.symm
        | succ k => rw [powSucc, mul_assoc, horth i hi j hj hji.symm, mul_zero]
      exact hmul
    · intro h; exact (h hi).elim

/-- In any non-unital $C^*$-algebra, a finite sum of pairwise orthogonal elements has norm bounded
by the supremum of the individual norms. -/
lemma norm_sum_orthogonal_le {ι B : Type*} [NonUnitalCStarAlgebra B]
    (s : Finset ι) (d : ι → B) {M : ℝ} (hM : 0 ≤ M) (hd : ∀ i ∈ s, ‖d i‖ ≤ M)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → star (d i) * d j = 0 ∧ d i * star (d j) = 0) :
    ‖∑ i ∈ s, d i‖ ≤ M := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [hM]
  set y : B := ∑ i ∈ s, d i
  set w : B := star y * y
  have hw_eq : w = ∑ i ∈ s, star (d i) * d i := by
    dsimp [w, y]
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · intro j hj hji; exact (horth i hi j hj hji.symm).1
    · intro h; exact (h hi).elim
  have hw_sa : IsSelfAdjoint w := by
    rw [IsSelfAdjoint, star_mul, star_star]
  have hw_orth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (star (d i) * d i) * (star (d j) * d j) = 0 := by
    intro i hi j hj hij
    calc (star (d i) * d i) * (star (d j) * d j)
        = star (d i) * (d i * star (d j)) * d j := by simp only [mul_assoc]
      _ = 0 := by rw [(horth i hi j hj hij).2, mul_zero, zero_mul]
  have hbound : ∀ m : ℕ, ‖y‖ ^ (2 ^ (m + 1)) ≤ (s.card : ℝ) * M ^ (2 ^ (m + 1)) := by
    intro m
    have hpow : ‖y‖ ^ (2 ^ (m + 1)) = ‖powSucc w (2 ^ m - 1)‖ := by
      rw [norm_powSucc_two_pow_sub_one hw_sa m, CStarRing.norm_star_mul_self,
        ← sq, ← pow_mul, mul_comm 2, ← pow_succ]
    rw [hpow, hw_eq, sum_powSucc_of_mul_eq_zero s _ hw_orth]
    refine (norm_sum_le _ _).trans ?_
    have h2m : (2 ^ m - 1) + 1 = 2 ^ m := Nat.sub_add_cancel Nat.one_le_two_pow
    have hterm : ∀ i ∈ s, ‖powSucc (star (d i) * d i) (2 ^ m - 1)‖ ≤ M ^ (2 ^ (m + 1)) := by
      intro i hi
      calc ‖powSucc (star (d i) * d i) (2 ^ m - 1)‖
          ≤ ‖star (d i) * d i‖ ^ ((2 ^ m - 1) + 1) := norm_powSucc_le _ _
        _ = (‖d i‖ ^ 2) ^ (2 ^ m) := by rw [h2m, CStarRing.norm_star_mul_self, sq]
        _ ≤ (M ^ 2) ^ (2 ^ m) := by gcongr; exact hd i hi
        _ = M ^ (2 ^ (m + 1)) := by rw [← pow_mul, mul_comm, ← pow_succ]
    calc ∑ i ∈ s, ‖powSucc (star (d i) * d i) (2 ^ m - 1)‖
        ≤ ∑ _i ∈ s, M ^ (2 ^ (m + 1)) := Finset.sum_le_sum hterm
      _ = (s.card : ℝ) * M ^ (2 ^ (m + 1)) := by simp
  have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hpow0 : Tendsto (fun m : ℕ => (((2 ^ (m + 1) : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp
        ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 1)))
  have hrpow : Tendsto (fun m : ℕ => (s.card : ℝ) ^ (((2 ^ (m + 1) : ℕ) : ℝ))⁻¹)
      atTop (𝓝 ((s.card : ℝ) ^ (0 : ℝ))) :=
    (Real.continuous_const_rpow hcard_pos.ne').tendsto 0 |>.comp hpow0
  have hlim : Tendsto (fun m : ℕ => (s.card : ℝ) ^ (((2 ^ (m + 1) : ℕ) : ℝ))⁻¹ * M)
      atTop (𝓝 M) := by
    simpa using hrpow.mul_const M
  refine ge_of_tendsto hlim (Eventually.of_forall fun m ↦ ?_)
  have he : (0 : ℝ) < ((2 ^ (m + 1) : ℕ) : ℝ) := by positivity
  have hroot := Real.rpow_le_rpow (by positivity) (hbound m) (inv_nonneg.mpr he.le)
  rw [Real.mul_rpow hcard_pos.le (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_mul (norm_nonneg y), ← Real.rpow_natCast, ← Real.rpow_mul hM] at hroot
  have hcancel : ((2 ^ (m + 1) : ℕ) : ℝ) * (((2 ^ (m + 1) : ℕ) : ℝ))⁻¹ = 1 :=
    mul_inv_cancel₀ he.ne'
  rwa [hcancel, Real.rpow_one, Real.rpow_one] at hroot

/-- Any family of pairwise orthogonal nonzero projections in a non-unital $C^*$-algebra `B`
induces an injective non-unital $*$-algebra homomorphism $c_0(I) \hookrightarrow B$. -/
theorem exists_emb_c0_of_orthogonalProj {I B : Type*} [NonUnitalCStarAlgebra B]
    (p : I → B) (hp : ∀ α, IsStarProjection (p α))
    (horth : ∀ α β, α ≠ β → p α * p β = 0) (hne : ∀ α, p α ≠ 0) :
    ∃ φ : c0 I →⋆ₙₐ[ℂ] B, Function.Injective φ ∧ ∀ α, φ (c0Proj α) = p α := by
  classical
  let _ : TopologicalSpace I := ⊥
  have : DiscreteTopology I := ⟨rfl⟩
  have hp_norm : ∀ α, ‖p α‖ ≤ 1 := fun α ↦ by
    have hsq : ‖p α‖ ^ 2 ≤ ‖p α‖ := by
      calc ‖p α‖ ^ 2 = ‖star (p α) * p α‖ := by rw [sq, ← CStarRing.norm_star_mul_self]
        _ = ‖p α‖ := by rw [(hp α).2.star_eq, (hp α).1.eq]
        _ ≤ ‖p α‖ := le_rfl
    nlinarith [norm_nonneg (p α)]
  have horth_star : ∀ α β, α ≠ β → star (p α) * p β = 0 ∧ p α * star (p β) = 0 := by
    intro α β hab
    rw [(hp α).2.star_eq, (hp β).2.star_eq]
    exact ⟨horth α β hab, horth α β hab⟩
  have hsum : ∀ x : c0 I, Summable (fun α : I => x α • p α) := by
    intro x
    rw [summable_iff_cauchySeq_finset, Metric.cauchySeq_iff]
    intro ε hε
    have hfin : {α : I | ¬‖x α‖ < ε / 3}.Finite :=
      eventually_cofinite.1 (NormedAddGroup.tendsto_nhds_zero.1 x.tendsto_cofinite _
        (by linarith))
    refine ⟨hfin.toFinset, fun s hs t ht ↦ ?_⟩
    have hdiff : (∑ α ∈ s, x α • p α) - (∑ α ∈ t, x α • p α) =
        (∑ α ∈ s \ t, x α • p α) - (∑ α ∈ t \ s, x α • p α) := by
      rw [← Finset.sum_sdiff_sub_sum_sdiff]
    rw [dist_eq_norm, hdiff]
    have hbound_diff : ∀ u : Finset I, Disjoint u hfin.toFinset →
        ‖∑ α ∈ u, x α • p α‖ ≤ ε / 3 := by
      intro u hu
      refine norm_sum_orthogonal_le u (fun α => x α • p α) (by linarith) ?_ ?_
      · intro α hα
        have hnot : α ∉ hfin.toFinset := Finset.disjoint_left.mp hu hα
        have hlt : ‖x α‖ < ε / 3 := not_not.1 fun hge ↦ hnot (hfin.mem_toFinset.2 hge)
        calc ‖x α • p α‖ = ‖x α‖ * ‖p α‖ := norm_smul _ _
          _ ≤ (ε / 3) * 1 := mul_le_mul hlt.le (hp_norm α) (norm_nonneg _) (by linarith)
          _ = ε / 3 := mul_one _
      · intro α _ β _ hab
        rcases horth_star α β hab with ⟨h1, h2⟩
        refine ⟨?_, ?_⟩
        · rw [star_smul, smul_mul_smul_comm, h1, smul_zero]
        · rw [star_smul, smul_mul_smul_comm, h2, smul_zero]
    have hst : Disjoint (s \ t) hfin.toFinset :=
      Finset.disjoint_left.mpr fun α hα hmem ↦ (Finset.mem_sdiff.mp hα).2 (ht hmem)
    have hts : Disjoint (t \ s) hfin.toFinset :=
      Finset.disjoint_left.mpr fun α hα hmem ↦ (Finset.mem_sdiff.mp hα).2 (hs hmem)
    calc ‖(∑ α ∈ s \ t, x α • p α) - (∑ α ∈ t \ s, x α • p α)‖
        ≤ ‖∑ α ∈ s \ t, x α • p α‖ + ‖∑ α ∈ t \ s, x α • p α‖ := norm_sub_le _ _
      _ ≤ ε / 3 + ε / 3 := add_le_add (hbound_diff _ hst) (hbound_diff _ hts)
      _ < ε := by linarith
  have hmul_proj : ∀ (x : c0 I) (α₀ : I), (∑' α : I, x α • p α) * p α₀ = x α₀ • p α₀ := by
    intro x α₀
    have h1 : HasSum (fun α : I => (x α • p α) * p α₀) ((∑' α : I, x α • p α) * p α₀) :=
      (hsum x).hasSum.mul_right (p α₀)
    have h2 : HasSum (fun α : I => (x α • p α) * p α₀) (x α₀ • p α₀) := by
      have h2' : HasSum (fun α : I => (x α • p α) * p α₀) ((x α₀ • p α₀) * p α₀) :=
        hasSum_single α₀ fun α hα ↦ by rw [smul_mul_assoc, horth α α₀ hα, smul_zero]
      rwa [smul_mul_assoc, (hp α₀).1.eq] at h2'
    exact h1.unique h2
  refine ⟨
    { toFun := fun x => ∑' α : I, x α • p α
      map_smul' := fun c x => by
        change ∑' α : I, (c * x α) • p α = c • ∑' α : I, x α • p α
        simp_rw [mul_smul]
        exact (hsum x).tsum_const_smul c
      map_zero' := by simp
      map_add' := fun x y => by
        change ∑' α : I, (x α + y α) • p α = (∑' α : I, x α • p α) + ∑' α : I, y α • p α
        simp_rw [add_smul]
        exact (hsum x).tsum_add (hsum y)
      map_mul' := fun x y => by
        change ∑' α : I, (x α * y α) • p α = (∑' α : I, x α • p α) * ∑' β : I, y β • p β
        have hright : HasSum (fun β : I => (∑' α : I, x α • p α) * (y β • p β))
            ((∑' α : I, x α • p α) * ∑' β : I, y β • p β) :=
          (hsum y).hasSum.mul_left _
        have hdiag : ∀ β : I, (∑' α : I, x α • p α) * (y β • p β) = (x β * y β) • p β := by
          intro β
          rw [mul_smul_comm, hmul_proj x β, smul_smul, mul_comm]
        simp_rw [hdiag] at hright
        exact (hsum (x * y)).hasSum.unique hright
      map_star' := fun x => by
        change ∑' α : I, star (x α) • p α = star (∑' α : I, x α • p α)
        have hstar : HasSum (fun α : I => star (x α • p α)) (star (∑' α : I, x α • p α)) :=
          (hsum x).hasSum.star
        simp_rw [star_smul, (hp _).2.star_eq] at hstar
        exact (hsum (star x)).hasSum.unique hstar },
    ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    ext α₀
    have hx' : ∑' α : I, x α • p α = 0 := hx
    have h0 : (∑' α : I, x α • p α) * p α₀ = 0 := by rw [hx', zero_mul]
    rw [hmul_proj] at h0
    exact (smul_eq_zero.mp h0).resolve_right (hne α₀)
  · intro α₀
    change ∑' α : I, (c0Proj α₀ α) • p α = p α₀
    rw [tsum_eq_single α₀]
    · simp [c0Proj_apply]
    · intro α hα; simp [c0Proj_apply, hα]

end OrthogonalSums

/-! ### Almost Disjoint Families and Lemma `\label{c_0(c)}` -/

section AlmostDisjointAndC0Continuum

/-- Prefix code set in $\mathbb{N}$ associated to a binary sequence $f : \mathbb{N} \to
\mathrm{Bool}$. -/
private def prefixCodeSet (f : ℕ → Bool) : Set ℕ :=
  Set.range fun n : ℕ => Encodable.encode (List.ofFn fun i : Fin n => f i)

private lemma prefixCodeSet_infinite (f : ℕ → Bool) : (prefixCodeSet f).Infinite := by
  refine Set.infinite_range_of_injective fun m n h ↦ ?_
  have hlist := Encodable.encode_injective h
  simpa using congrArg List.length hlist

private lemma prefixCodeSet_inter_finite {f g : ℕ → Bool} (hfg : f ≠ g) :
    (prefixCodeSet f ∩ prefixCodeSet g).Finite := by
  have hex : ∃ k : ℕ, f k ≠ g k := Function.ne_iff.mp hfg
  obtain ⟨k, hk⟩ := hex
  refine ((Set.finite_Iic k).image
    (fun n : ℕ => Encodable.encode (List.ofFn fun i : Fin n => f i))).subset ?_
  rintro x ⟨⟨m, rfl⟩, ⟨n, hmn⟩⟩
  have hlist : List.ofFn (fun i : Fin n => g i) = List.ofFn (fun i : Fin m => f i) :=
    Encodable.encode_injective hmn
  have hlen : n = m := by simpa using congrArg List.length hlist
  subst hlen
  refine ⟨n, ?_, rfl⟩
  by_contra hgt
  have hlt : k < n := lt_of_not_ge hgt
  have hget := congrArg (fun l : List Bool => l[k]?) hlist
  simp [hlt] at hget
  exact hk hget.symm

/-- Existence of an almost disjoint family of infinite subsets of $\mathbb{N}$ of cardinality
$2^{\aleph_0}$ (`Cardinal.continuum`). -/
theorem exists_almostDisjoint_continuum :
    ∃ A : Cardinal.continuum.{0}.out → Set ℕ,
      (∀ α, (A α).Infinite) ∧ (∀ α β, α ≠ β → (A α ∩ A β).Finite) := by
  have hcard : Cardinal.mk (Cardinal.continuum.{0}.out) = Cardinal.mk (ℕ → Bool) := by
    simp only [Cardinal.mk_out, Cardinal.mk_pi, Cardinal.prod_const, Cardinal.mk_bool,
      Cardinal.mk_nat, Cardinal.lift_id, Cardinal.two_power_aleph0]
  obtain ⟨e⟩ := Cardinal.eq.mp hcard
  refine ⟨fun α => prefixCodeSet (e α),
    fun α => prefixCodeSet_infinite (e α),
    fun α β hab => prefixCodeSet_inter_finite (e.injective.ne hab)⟩

/-- Indicator sequence in $\ell^\infty(\mathbb{N}, \mathbb{C})$ of a subset $S \subseteq
\mathbb{N}$. -/
noncomputable def indSeq (S : Set ℕ) : lp (fun _ : ℕ => ℂ) ⊤ :=
  ⟨S.indicator 1, memℓp_infty ⟨1, by
    rintro _ ⟨n, rfl⟩
    by_cases hn : n ∈ S <;> simp [hn]⟩⟩

private lemma indSeq_apply (S : Set ℕ) (n : ℕ) :
    indSeq S n = S.indicator 1 n := rfl

private lemma isStarProjection_indSeq (S : Set ℕ) : IsStarProjection (indSeq S) := by
  rw [isStarProjection_iff]
  refine ⟨?_, ?_⟩
  · ext n; by_cases hn : n ∈ S <;> simp [indSeq_apply, hn]
  · ext n; by_cases hn : n ∈ S <;> simp [indSeq_apply, hn]

private lemma indSeq_mul_indSeq (S T : Set ℕ) : indSeq S * indSeq T = indSeq (S ∩ T) := by
  ext n
  simp only [lp.infty_coeFn_mul, Pi.mul_apply, indSeq_apply]
  by_cases hnS : n ∈ S <;> by_cases hnT : n ∈ T <;> simp [hnS, hnT]

private lemma indSeq_not_mem_reducedIdeal_fin {S : Set ℕ} (hS : S.Infinite) :
    indSeq S ∉ reducedIdeal (fun _ : ℕ => ℂ) (Order.Ideal.finiteIdeal ℕ) := by
  intro hmem
  rw [mem_reducedIdeal_iff, Metric.mem_closure_iff] at hmem
  obtain ⟨y, hy_mem, hy_dist⟩ := hmem (1 / 2) (by norm_num)
  have hfin : {n : ℕ | y n ≠ 0}.Finite := (Order.Ideal.mem_finiteIdeal_iff _).mp hy_mem
  obtain ⟨n, hnS, hny⟩ := (hS.sdiff hfin).nonempty
  have hy0 : y n = 0 := not_not.mp hny
  have hle : ‖(indSeq S - y) n‖ ≤ dist (indSeq S) y := by
    rw [dist_eq_norm]
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero (indSeq S - y) n
  simp [indSeq_apply, hnS, hy0] at hle
  linarith

/-- **Lemma `\label{c_0(c)}`**: there is an injective non-unital $*$-algebra homomorphism from
$c_0(2^{\aleph_0})$ into $\ell_\infty / c_0$. -/
theorem exists_emb_c0Continuum_linftyModC0 :
    ∃ φ : c0 Cardinal.continuum.{0}.out →⋆ₙₐ[ℂ]
      (lp (fun _ : ℕ => ℂ) ⊤ ⧸ reducedIdeal (fun _ : ℕ => ℂ) (Order.Ideal.finiteIdeal ℕ)),
      Function.Injective φ := by
  obtain ⟨A, hA_inf, hA_ad⟩ := exists_almostDisjoint_continuum
  let π := TwoSidedIdeal.Quotient.mkStarAlgHom
    (reducedIdeal (fun _ : ℕ => ℂ) (Order.Ideal.finiteIdeal ℕ))
  let p : Cardinal.continuum.{0}.out →
      (lp (fun _ : ℕ => ℂ) ⊤ ⧸ reducedIdeal (fun _ : ℕ => ℂ) (Order.Ideal.finiteIdeal ℕ)) :=
    fun α => π (indSeq (A α))
  obtain ⟨φ, hφ_inj, _⟩ := exists_emb_c0_of_orthogonalProj p
    (fun α => isStarProjection_map π (isStarProjection_indSeq (A α)))
    (fun α β hab => by
      dsimp [p, π]
      rw [← map_mul, indSeq_mul_indSeq]
      have hmem : indSeq (A α ∩ A β) ∈
          reducedRawIdeal (fun _ : ℕ => ℂ) (Order.Ideal.finiteIdeal ℕ) := by
        rw [mem_reducedRawIdeal_iff, Order.Ideal.mem_finiteIdeal_iff]
        refine (hA_ad α β hab).subset fun n hn ↦ ?_
        by_contra hnot
        simp [indSeq_apply, hnot] at hn
      rw [TwoSidedIdeal.Quotient.mkStarAlgHom_apply]
      exact TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr
        (TwoSidedIdeal.le_topologicalClosure
          (reducedRawIdeal (fun _ : ℕ => ℂ) (Order.Ideal.finiteIdeal ℕ)) hmem))
    (fun α h0 => by
      dsimp [p, π] at h0
      rw [TwoSidedIdeal.Quotient.mkStarAlgHom_apply] at h0
      exact indSeq_not_mem_reducedIdeal_fin (hA_inf α)
        (TwoSidedIdeal.Quotient.eq_zero_iff_mem.mp h0))
  exact ⟨φ, hφ_inj⟩

private lemma isStarProjection_diagonalCLM_indSeq (S : Set ℕ) :
    IsStarProjection (lp.diagonalCLM (p := 2) (indSeq S)) := by
  rw [isStarProjection_iff]
  refine ⟨?_, ?_⟩
  · ext x n
    simp only [mul_apply_eq_comp, lp.diagonalCLM_apply, indSeq_apply]
    by_cases hn : n ∈ S <;> simp [hn]
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    simp only [lp.inner_eq_tsum]
    refine tsum_congr fun n ↦ ?_
    by_cases hn : n ∈ S <;> simp [indSeq_apply, hn]

private lemma not_isCompactOperator_diagonalCLM_indSeq {S : Set ℕ} (hS : S.Infinite) :
    ¬ IsCompactOperator (lp.diagonalCLM (p := 2) (indSeq S)) := by
  intro hcpt
  have htb : TotallyBounded
      ((lp.diagonalCLM (p := 2) (indSeq S)) '' Metric.closedBall 0 1) :=
    (hcpt.isCompact_closure_image_closedBall 1).totallyBounded.subset subset_closure
  obtain ⟨t, ht⟩ := Metric.totallyBounded_iff.mp htb (1 / 2) (by norm_num)
  have hmem : ∀ n : S, ∃ y ∈ t,
      lp.single (E := fun _ : ℕ => ℂ) 2 n.1 (1 : ℂ) ∈ Metric.ball y (1 / 2) := by
    intro n
    have hdiag : lp.diagonalCLM (p := 2) (indSeq S)
        (lp.single (E := fun _ : ℕ => ℂ) 2 n.1 (1 : ℂ)) =
        lp.single (E := fun _ : ℕ => ℂ) 2 n.1 (1 : ℂ) := by
      ext m; simp [indSeq_apply, n.2, lp.single_apply]
    have hball : lp.single (E := fun _ : ℕ => ℂ) 2 n.1 (1 : ℂ) ∈
        (lp.diagonalCLM (p := 2) (indSeq S)) '' Metric.closedBall 0 1 := by
      refine ⟨lp.single (E := fun _ : ℕ => ℂ) 2 n.1 (1 : ℂ), ?_, hdiag⟩
      simp [Metric.mem_closedBall, lp.norm_single]
    obtain ⟨y, hyt, hball⟩ := Set.mem_iUnion₂.mp (ht.2 hball)
    exact ⟨y, hyt, hball⟩
  choose f hf_mem hf_ball using hmem
  have : Infinite S := hS.to_subtype
  have : Finite t := ht.1.to_subtype
  obtain ⟨y, hy_inf⟩ := Finite.exists_infinite_fiber (f := fun n : S => (⟨f n, hf_mem n⟩ : t))
  have hy_set : ((fun n : S => (⟨f n, hf_mem n⟩ : t)) ⁻¹' {y}).Infinite :=
    Set.infinite_coe_iff.mp hy_inf
  obtain ⟨n, hn_eq⟩ := hy_set.nonempty
  obtain ⟨m, hm_eq, hnm⟩ := (hy_set.sdiff (Set.finite_singleton n)).nonempty
  have hnm' : n.1 ≠ m.1 := fun h => hnm (Subtype.ext h.symm)
  have hfnm : f n = f m :=
    congrArg Subtype.val ((hn_eq : (⟨f n, hf_mem n⟩ : t) = y).trans hm_eq.symm)
  have hdist : dist (lp.single (E := fun _ : ℕ => ℂ) 2 n.1 (1 : ℂ))
      (lp.single (E := fun _ : ℕ => ℂ) 2 m.1 (1 : ℂ)) < 1 := by
    calc dist (lp.single (E := fun _ : ℕ => ℂ) 2 n.1 (1 : ℂ))
          (lp.single (E := fun _ : ℕ => ℂ) 2 m.1 (1 : ℂ))
        ≤ dist (lp.single (E := fun _ : ℕ => ℂ) 2 n.1 (1 : ℂ)) (f n) +
            dist (f n) (lp.single (E := fun _ : ℕ => ℂ) 2 m.1 (1 : ℂ)) :=
          dist_triangle _ _ _
      _ = dist (lp.single (E := fun _ : ℕ => ℂ) 2 n.1 (1 : ℂ)) (f n) +
            dist (lp.single (E := fun _ : ℕ => ℂ) 2 m.1 (1 : ℂ)) (f m) := by
          rw [hfnm, dist_comm (f m)]
      _ < 1 / 2 + 1 / 2 := add_lt_add (hf_ball n) (hf_ball m)
      _ = 1 := by norm_num
  have hge : (1 : ℝ) ≤ dist (lp.single (E := fun _ : ℕ => ℂ) 2 n.1 (1 : ℂ))
      (lp.single (E := fun _ : ℕ => ℂ) 2 m.1 (1 : ℂ)) := by
    rw [dist_eq_norm]
    have hcoord := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      ((lp.single (E := fun _ : ℕ => ℂ) 2 n.1 (1 : ℂ) : lp (fun _ : ℕ => ℂ) 2) -
        (lp.single (E := fun _ : ℕ => ℂ) 2 m.1 (1 : ℂ) : lp (fun _ : ℕ => ℂ) 2)) n.1
    simpa [lp.single_apply, hnm'] using hcoord
  linarith

/-- Embedding of $c_0(2^{\aleph_0})$ into the Calkin algebra $\mathcal{Q}(\ell_2)$, yielding a
pairwise orthogonal family of projections of cardinality $2^{\aleph_0}$ in $\mathcal{Q}(\ell_2)$.
-/
theorem exists_emb_c0Continuum_calkin :
    ∃ φ : c0 Cardinal.continuum.{0}.out →⋆ₙₐ[ℂ]
      ContinuousLinearMap.CalkinAlgebra ℂ (lp (fun _ : ℕ => ℂ) 2),
      Function.Injective φ := by
  classical
  obtain ⟨A, hA_inf, hA_ad⟩ := exists_almostDisjoint_continuum
  let π := (ContinuousLinearMap.calkinStarAlgHom (lp (fun _ : ℕ => ℂ) 2)).toNonUnitalStarAlgHom
  let p : Cardinal.continuum.{0}.out →
      ContinuousLinearMap.CalkinAlgebra ℂ (lp (fun _ : ℕ => ℂ) 2) :=
    fun α => π (lp.diagonalCLM (p := 2) (indSeq (A α)))
  obtain ⟨φ, hφ_inj, _⟩ := exists_emb_c0_of_orthogonalProj p
    (fun α => isStarProjection_map π (isStarProjection_diagonalCLM_indSeq (A α)))
    (fun α β hab => by
      dsimp [p, π]
      rw [← map_mul, ContinuousLinearMap.mul_def, ← lp.diagonalCLM_mul, indSeq_mul_indSeq]
      have hfin := hA_ad α β hab
      have hcpt : IsCompactOperator (lp.diagonalCLM (p := 2) (indSeq (A α ∩ A β))) := by
        refine lp.isCompactOperator_diagonalCLM _ ?_
        refine tendsto_const_nhds.congr' ?_
        have hfin' : {n : ℕ | ¬ indSeq (A α ∩ A β) n = 0}.Finite := by
          refine hfin.subset fun n hn ↦ ?_
          by_contra hnot
          simp [indSeq_apply, hnot] at hn
        filter_upwards [eventually_cofinite.mpr hfin'] with n hn
        simp [hn]
      simp [ContinuousLinearMap.calkinMk_eq_zero_iff.mpr hcpt])
    (fun α h0 => by
      have hcpt : IsCompactOperator (lp.diagonalCLM (p := 2) (indSeq (A α))) := by
        simpa [p, π] using h0
      exact not_isCompactOperator_diagonalCLM_indSeq (hA_inf α) hcpt)
  exact ⟨φ, hφ_inj⟩

end AlmostDisjointAndC0Continuum

/-! ### Section 4 Reduction Embedding into Reduced Products -/

section ReducedProductReduction

/-- **Section 4 reduction embedding (Theorem `\label{reduced_products}`)**: if each $C^*$-algebra
$\mathcal{A}_n$ admits a pairwise orthogonal family of projections of cardinality $2^{\aleph_0}$
and $(B_m)_{m \in \mathbb{N}}$ is a pairwise disjoint family of subsets of $\mathbb{N}$ outside
the ideal $\mathcal{I}$, then $(c_0(2^{\aleph_0}))^{\mathbb{N}}$ embeds into the reduced product
$\prod_{n \in \mathbb{N}} \mathcal{A}_n / \bigoplus_{\mathcal{I}} \mathcal{A}_n$. -/
theorem exists_emb_c0ContinuumProd_reducedProduct
    (A : ℕ → Type*) [∀ n, NonUnitalCStarAlgebra (A n)]
    (hproj : ∀ n, ∃ p : Cardinal.continuum.{0}.out → A n,
      (∀ α, IsStarProjection (p α)) ∧ (∀ α β, α ≠ β → p α * p β = 0) ∧ (∀ α, p α ≠ 0))
    (I : Order.Ideal (Set ℕ))
    (hinf : ∃ B : ℕ → Set ℕ, Pairwise (fun i j => Disjoint (B i) (B j)) ∧ ∀ m, B m ∉ I) :
    ∃ Ψ : lp (fun _ : ℕ => c0 Cardinal.continuum.{0}.out) ⊤ →⋆ₙₐ[ℂ]
      ((lp A ⊤) ⧸ reducedIdeal A I),
      Function.Injective Ψ := by
  classical
  choose p hp_proj hp_orth hp_ne using hproj
  choose T hT_inj _ using fun n => exists_emb_c0_of_orthogonalProj (p n) (hp_proj n)
    (hp_orth n) (hp_ne n)
  obtain ⟨B, hB_disj, hB_not_mem⟩ := hinf
  let k : ℕ → ℕ := fun n => if h : ∃ m, n ∈ B m then h.choose else 0
  have hk_spec : ∀ {m n : ℕ}, n ∈ B m → k n = m := by
    intro m n hn
    have hex : ∃ m', n ∈ B m' := ⟨m, hn⟩
    dsimp [k]
    simp only [hex, ↓reduceDIte]
    by_contra hne
    exact Set.disjoint_left.mp (hB_disj hne) hex.choose_spec hn
  have hT_norm : ∀ (n : ℕ) (x : c0 Cardinal.continuum.{0}.out), ‖T n x‖ = ‖x‖ :=
    fun n x => NonUnitalStarAlgHom.norm_map (T n) (hT_inj n) x
  let Tprod : lp (fun _ : ℕ => c0 Cardinal.continuum.{0}.out) ⊤ →⋆ₙₐ[ℂ] lp A ⊤ :=
    { toFun := fun s =>
        ⟨fun n => T n (s (k n)),
          memℓp_infty ⟨‖s‖, by
            rintro _ ⟨n, rfl⟩
            dsimp only
            rw [hT_norm]
            exact lp.norm_apply_le_norm ENNReal.top_ne_zero s (k n)⟩⟩
      map_smul' := fun c s => by ext n; exact map_smul (T n) c (s (k n))
      map_zero' := by ext n; exact map_zero (T n)
      map_add' := fun s₁ s₂ => by ext n; exact map_add (T n) (s₁ (k n)) (s₂ (k n))
      map_mul' := fun s₁ s₂ => by ext n; exact map_mul (T n) (s₁ (k n)) (s₂ (k n))
      map_star' := fun s => by ext n; exact map_star (T n) (s (k n)) }
  let π := TwoSidedIdeal.Quotient.mkStarAlgHom (reducedIdeal A I)
  refine ⟨π.comp Tprod, ?_⟩
  rw [injective_iff_map_eq_zero]
  intro s hs
  by_contra hs0
  have hex : ∃ m : ℕ, s m ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hs0 (lp.ext (funext hall))
  obtain ⟨m, hsm⟩ := hex
  have hsm_pos : 0 < ‖s m‖ := norm_pos_iff.mpr hsm
  rw [NonUnitalStarAlgHom.comp_apply, TwoSidedIdeal.Quotient.mkStarAlgHom_apply] at hs
  have hmem : Tprod s ∈ reducedIdeal A I := TwoSidedIdeal.Quotient.eq_zero_iff_mem.mp hs
  rw [mem_reducedIdeal_iff] at hmem
  obtain ⟨y, hy_mem, hy_dist⟩ := Metric.mem_closure_iff.mp hmem (‖s m‖) hsm_pos
  have hsupp : {n : ℕ | y n ≠ 0} ∈ I := hy_mem
  have hnot_sub : ¬ B m ⊆ {n : ℕ | y n ≠ 0} := fun hsub ↦ hB_not_mem m (I.lower hsub hsupp)
  obtain ⟨n, hnB, hyn_not⟩ := Set.not_subset.mp hnot_sub
  have hyn : y n = 0 := not_not.mp hyn_not
  have hle : ‖(Tprod s - y) n‖ ≤ dist (Tprod s) y := by
    rw [dist_eq_norm]
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero (Tprod s - y) n
  have hkn : k n = m := hk_spec hnB
  have hterm : ‖(Tprod s - y) n‖ = ‖s m‖ := by
    rw [lp.coeFn_sub, Pi.sub_apply, hyn, sub_zero]
    change ‖T n (s (k n))‖ = ‖s m‖
    rw [hkn, hT_norm]
  linarith

end ReducedProductReduction

/-! ### Lemma `\label{blablabla_embedding}`: Diagonal Multiplier into Corona of Stabilization -/

section CoronaStabilizationEmbedding

open CStarAlgebra

/-- Left action of a bounded sequence $S = (a_n)_{n \in \mathbb{N}} \in \mathcal{A}^{\mathbb{N}}$
on finitely supported matrices $\mathrm{FinMat}(\mathcal{A})$ via $(L_S X)_{i,j} = a_i X_{i,j}$. -/
noncomputable def leftFinMat {A : Type*} [NonUnitalCStarAlgebra A]
    (S : lp (fun _ : ℕ => A) ⊤) (X : FinMat A) : FinMat A where
  toFinsupp := Finsupp.onFinset X.toFinsupp.support
    (fun p => S p.1 * X.toFinsupp p)
    (fun p hp => by
      by_contra hmem
      have hX0 : X.toFinsupp p = 0 := Finsupp.notMem_support_iff.mp hmem
      exact hp (by simp [hX0]))

/-- Right action of a bounded sequence $S = (a_n)_{n \in \mathbb{N}} \in \mathcal{A}^{\mathbb{N}}$
on finitely supported matrices $\mathrm{FinMat}(\mathcal{A})$ via $(R_S X)_{i,j} = X_{i,j} a_j$. -/
noncomputable def rightFinMat {A : Type*} [NonUnitalCStarAlgebra A]
    (S : lp (fun _ : ℕ => A) ⊤) (X : FinMat A) : FinMat A where
  toFinsupp := Finsupp.onFinset X.toFinsupp.support
    (fun p => X.toFinsupp p * S p.2)
    (fun p hp => by
      by_contra hmem
      have hX0 : X.toFinsupp p = 0 := Finsupp.notMem_support_iff.mp hmem
      exact hp (by simp [hX0]))

lemma leftFinMat_apply {A : Type*} [NonUnitalCStarAlgebra A]
    (S : lp (fun _ : ℕ => A) ⊤) (X : FinMat A) (i j : ℕ) :
    (leftFinMat S X).toFinsupp (i, j) = S i * X.toFinsupp (i, j) := rfl

lemma rightFinMat_apply {A : Type*} [NonUnitalCStarAlgebra A]
    (S : lp (fun _ : ℕ => A) ⊤) (X : FinMat A) (i j : ℕ) :
    (rightFinMat S X).toFinsupp (i, j) = X.toFinsupp (i, j) * S j := rfl

lemma bound_leftFinMat_le {A : Type*} [NonUnitalCStarAlgebra A]
    (S : lp (fun _ : ℕ => A) ⊤) (X : FinMat A) : (leftFinMat S X).bound ≤ X.bound := by
  refine Finset.sup_le fun p hp ↦ ?_
  have hne := Finsupp.mem_support_iff.mp hp
  rw [leftFinMat_apply] at hne
  have hX : X.toFinsupp p ≠ 0 := fun h0 ↦ hne (by simp [h0])
  have hlt := FinMat.lt_bound_of_ne_zero hX; omega

lemma bound_rightFinMat_le {A : Type*} [NonUnitalCStarAlgebra A]
    (S : lp (fun _ : ℕ => A) ⊤) (X : FinMat A) : (rightFinMat S X).bound ≤ X.bound := by
  refine Finset.sup_le fun p hp ↦ ?_
  have hne := Finsupp.mem_support_iff.mp hp
  rw [rightFinMat_apply] at hne
  have hX : X.toFinsupp p ≠ 0 := fun h0 ↦ hne (by simp [h0])
  have hlt := FinMat.lt_bound_of_ne_zero hX; omega

lemma leftFinMat_single {A : Type*} [NonUnitalCStarAlgebra A]
    (S : lp (fun _ : ℕ => A) ⊤) (i j : ℕ) (x : A) :
    leftFinMat S (FinMat.single i j x) = FinMat.single i j (S i * x) := by
  ext r s
  simp only [leftFinMat_apply, FinMat.single_toFinsupp, Finsupp.single_apply]
  split_ifs with h
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl
  · simp

lemma rightFinMat_single {A : Type*} [NonUnitalCStarAlgebra A]
    (S : lp (fun _ : ℕ => A) ⊤) (i j : ℕ) (x : A) :
    rightFinMat S (FinMat.single i j x) = FinMat.single i j (x * S j) := by
  ext r s
  simp only [rightFinMat_apply, FinMat.single_toFinsupp, Finsupp.single_apply]
  split_ifs with h
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl
  · simp

lemma rightFinMat_mul_eq_mul_leftFinMat {A : Type*} [NonUnitalCStarAlgebra A]
    (S : lp (fun _ : ℕ => A) ⊤) (X Y : FinMat A) :
    rightFinMat S X * Y = X * leftFinMat S Y := by
  let N := max X.bound Y.bound
  have hX : X.bound ≤ N := le_max_left _ _
  have hY : Y.bound ≤ N := le_max_right _ _
  have hRX : (rightFinMat S X).bound ≤ N := (bound_rightFinMat_le S X).trans hX
  have hLY : (leftFinMat S Y).bound ≤ N := (bound_leftFinMat_le S Y).trans hY
  refine FinMat.eq_of_toMatrix_eq (n := N)
    ((FinMat.bound_mul_le _ _).trans (max_le hRX hY))
    ((FinMat.bound_mul_le _ _).trans (max_le hX hLY)) ?_
  rw [FinMat.toMatrix_mul hRX hY, FinMat.toMatrix_mul hX hLY]
  ext i j
  rw [CStarMatrix.mul_apply, CStarMatrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [FinMat.toMatrix_apply, rightFinMat_apply, leftFinMat_apply, mul_assoc]

private def diagCStarMat {A : Type*} [NonUnitalCStarAlgebra A]
    (N : ℕ) (S : lp (fun _ : ℕ => A) ⊤) : CStarMatrix (Fin N) (Fin N) A :=
  CStarMatrix.ofMatrix <| Matrix.of fun i j : Fin N => if i = j then S i.1 else 0

private lemma diagCStarMat_apply {A : Type*} [NonUnitalCStarAlgebra A]
    (N : ℕ) (S : lp (fun _ : ℕ => A) ⊤) (i j : Fin N) :
    diagCStarMat N S i j = if i = j then S i.1 else 0 := rfl

private lemma diagCStarMat_eq_sum {A : Type*} [NonUnitalCStarAlgebra A]
    (N : ℕ) (S : lp (fun _ : ℕ => A) ⊤) :
    diagCStarMat N S = ∑ k : Fin N, diagSingleHom k A (S k.1) := by
  ext i j
  have hdiag : ∀ (k : Fin N) (a : A), diagSingleHom k A a = singleCStarMat k k a := fun _ _ ↦ rfl
  have hsum : ∀ (s : Finset (Fin N)) (f : Fin N → CStarMatrix (Fin N) (Fin N) A),
      (∑ c ∈ s, f c) i j = ∑ c ∈ s, f c i j := fun s f ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a t ha ih => rw [Finset.sum_cons, Finset.sum_cons]; exact congrArg (f a i j + ·) ih
  rw [hsum, diagCStarMat_apply]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i]
    · simp [hdiag, singleCStarMat_apply]
    · intro c _ hci; simp [hdiag, singleCStarMat_apply, hci.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · simp only [hij, ↓reduceIte]
    exact (Finset.sum_eq_zero fun c _ ↦ by
      simp only [hdiag, singleCStarMat_apply]
      split_ifs with h
      · exact (hij (h.1.trans h.2.symm)).elim
      · rfl).symm

private lemma norm_diagCStarMat_le {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (N : ℕ) (S : lp (fun _ : ℕ => A) ⊤) :
    ‖diagCStarMat N S‖ ≤ ‖S‖ := by
  have hdiag : ∀ (k : Fin N) (a : A), diagSingleHom k A a = singleCStarMat k k a := fun _ _ ↦ rfl
  rw [diagCStarMat_eq_sum]
  refine norm_sum_orthogonal_le Finset.univ (fun k : Fin N => diagSingleHom k A (S k.1))
    (norm_nonneg S) ?_ ?_
  · intro k _
    change ‖singleCStarMat k k (S k.1)‖ ≤ ‖S‖
    rw [norm_singleCStarMat]
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero S k.1
  · intro k₁ _ k₂ _ hk
    refine ⟨?_, ?_⟩
    · ext r s
      rw [CStarMatrix.mul_apply, CStarMatrix.zero_apply]
      exact Finset.sum_eq_zero fun c _ ↦ by
        simp only [CStarMatrix.star_apply, hdiag, singleCStarMat_apply]
        split_ifs with h1 h2
        · exact (hk (h1.1.symm.trans h2.1)).elim
        · simp
        · simp
        · simp
    · ext r s
      rw [CStarMatrix.mul_apply, CStarMatrix.zero_apply]
      exact Finset.sum_eq_zero fun c _ ↦ by
        simp only [CStarMatrix.star_apply, hdiag, singleCStarMat_apply]
        split_ifs with h1 h2
        · exact (hk (h1.2.symm.trans h2.2)).elim
        · simp
        · simp
        · simp

private lemma norm_leftFinMat_le {A : Type*} [NonUnitalCStarAlgebra A]
    (S : lp (fun _ : ℕ => A) ⊤) (X : FinMat A) :
    ‖leftFinMat S X‖ ≤ ‖S‖ * ‖X‖ := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  let _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let N := X.bound
  have hmat : (leftFinMat S X).toMatrix N = diagCStarMat N S * X.toMatrix N := by
    ext i j
    rw [CStarMatrix.mul_apply, Finset.sum_eq_single i]
    · simp [diagCStarMat_apply, leftFinMat_apply]
    · intro k _ hki
      simp [diagCStarMat_apply, hki.symm]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  have h1 : ‖leftFinMat S X‖ ≤ ‖(leftFinMat S X).toMatrix N‖ := by
    have hbd : (leftFinMat S X).bound ≤ N := bound_leftFinMat_le S X
    change ‖(leftFinMat S X).toMatrix (leftFinMat S X).bound‖ ≤ ‖(leftFinMat S X).toMatrix N‖
    rw [FinMat.toMatrix_eq_padZero le_rfl hbd, norm_padZeroHom]
  calc ‖leftFinMat S X‖ ≤ ‖(leftFinMat S X).toMatrix N‖ := h1
    _ = ‖diagCStarMat N S * X.toMatrix N‖ := by rw [hmat]
    _ ≤ ‖diagCStarMat N S‖ * ‖X.toMatrix N‖ := norm_mul_le _ _
    _ ≤ ‖S‖ * ‖X‖ := mul_le_mul (norm_diagCStarMat_le N S) le_rfl (norm_nonneg _) (norm_nonneg S)

private lemma norm_rightFinMat_le {A : Type*} [NonUnitalCStarAlgebra A]
    (S : lp (fun _ : ℕ => A) ⊤) (X : FinMat A) :
    ‖rightFinMat S X‖ ≤ ‖S‖ * ‖X‖ := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  let _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let N := X.bound
  have hmat : (rightFinMat S X).toMatrix N = X.toMatrix N * diagCStarMat N S := by
    ext i j
    rw [CStarMatrix.mul_apply, Finset.sum_eq_single j]
    · simp [diagCStarMat_apply, rightFinMat_apply]
    · intro k _ hkj
      simp [diagCStarMat_apply, hkj]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  have h1 : ‖rightFinMat S X‖ ≤ ‖(rightFinMat S X).toMatrix N‖ := by
    have hbd : (rightFinMat S X).bound ≤ N := bound_rightFinMat_le S X
    change ‖(rightFinMat S X).toMatrix (rightFinMat S X).bound‖ ≤ ‖(rightFinMat S X).toMatrix N‖
    rw [FinMat.toMatrix_eq_padZero le_rfl hbd, norm_padZeroHom]
  calc ‖rightFinMat S X‖ ≤ ‖(rightFinMat S X).toMatrix N‖ := h1
    _ = ‖X.toMatrix N * diagCStarMat N S‖ := by rw [hmat]
    _ ≤ ‖X.toMatrix N‖ * ‖diagCStarMat N S‖ := norm_mul_le _ _
    _ ≤ ‖S‖ * ‖X‖ := by
      rw [mul_comm]
      exact mul_le_mul (norm_diagCStarMat_le N S) le_rfl (norm_nonneg _) (norm_nonneg S)

lemma uniformContinuous_leftFinMat {A : Type*} [NonUnitalCStarAlgebra A]
    (S : lp (fun _ : ℕ => A) ⊤) : UniformContinuous (leftFinMat S) :=
  (LipschitzWith.of_dist_le_mul (K := ‖S‖₊) fun X Y ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : leftFinMat S X - leftFinMat S Y = leftFinMat S (X - Y) := by
      ext i j; simp [leftFinMat_apply, mul_sub]
    rw [hsub]
    exact norm_leftFinMat_le S (X - Y)).uniformContinuous

lemma uniformContinuous_rightFinMat {A : Type*} [NonUnitalCStarAlgebra A]
    (S : lp (fun _ : ℕ => A) ⊤) : UniformContinuous (rightFinMat S) :=
  (LipschitzWith.of_dist_le_mul (K := ‖S‖₊) fun X Y ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : rightFinMat S X - rightFinMat S Y = rightFinMat S (X - Y) := by
      ext i j; simp [rightFinMat_apply, sub_mul]
    rw [hsub]
    exact norm_rightFinMat_le S (X - Y)).uniformContinuous

lemma uniformContinuous_ofFinMat (A : Type*) [NonUnitalCStarAlgebra A] :
    UniformContinuous (CompactStabilization.ofFinMat A) :=
  (AddMonoidHomClass.isometry_of_norm (CompactStabilization.ofFinMat A)
    (CompactStabilization.norm_ofFinMat (A := A))).uniformContinuous

/-- Underlying double centralizer $(L_S, R_S)$ of the diagonal multiplier homomorphism $I_\infty$
evaluated at $S \in \mathcal{A}^{\mathbb{N}}$. -/
noncomputable def diagMultiplierFun (A : Type*) [NonUnitalCStarAlgebra A]
    (S : lp (fun _ : ℕ => A) ⊤) : 𝓜(ℂ, CompactStabilization A) :=
  DoubleCentralizer.ofCentral ℂ
    (UniformSpace.Completion.extension (CompactStabilization.ofFinMat A ∘ leftFinMat S))
    (UniformSpace.Completion.extension (CompactStabilization.ofFinMat A ∘ rightFinMat S))
    (fun x y ↦ by
      have hucL := (uniformContinuous_ofFinMat A).comp (uniformContinuous_leftFinMat S)
      have hucR := (uniformContinuous_ofFinMat A).comp (uniformContinuous_rightFinMat S)
      induction x, y using UniformSpace.Completion.induction_on₂ with
      | hp =>
        exact isClosed_eq
          ((UniformSpace.Completion.continuous_extension.comp continuous_fst).mul
            continuous_snd)
          (continuous_fst.mul
            (UniformSpace.Completion.continuous_extension.comp continuous_snd))
      | ih X Y =>
        change UniformSpace.Completion.extension (CompactStabilization.ofFinMat A ∘ rightFinMat S)
            (X : CompactStabilization A) * (Y : CompactStabilization A) =
          (X : CompactStabilization A) *
            UniformSpace.Completion.extension (CompactStabilization.ofFinMat A ∘ leftFinMat S)
              (Y : CompactStabilization A)
        rw [UniformSpace.Completion.extension_coe hucR, UniformSpace.Completion.extension_coe hucL]
        dsimp [Function.comp_def]
        change CompactStabilization.ofFinMat A (rightFinMat S X) *
            CompactStabilization.ofFinMat A Y =
          CompactStabilization.ofFinMat A X *
            CompactStabilization.ofFinMat A (leftFinMat S Y)
        rw [← map_mul, ← map_mul, rightFinMat_mul_eq_mul_leftFinMat])

@[simp]
lemma diagMultiplierFun_fst {A : Type*} [NonUnitalCStarAlgebra A]
    (S : lp (fun _ : ℕ => A) ⊤) (x : CompactStabilization A) :
    (diagMultiplierFun A S).fst x =
      UniformSpace.Completion.extension (CompactStabilization.ofFinMat A ∘ leftFinMat S) x := by
  rw [diagMultiplierFun, DoubleCentralizer.coe_ofCentral_fst]

@[simp]
lemma diagMultiplierFun_snd {A : Type*} [NonUnitalCStarAlgebra A]
    (S : lp (fun _ : ℕ => A) ⊤) (x : CompactStabilization A) :
    (diagMultiplierFun A S).snd x =
      UniformSpace.Completion.extension (CompactStabilization.ofFinMat A ∘ rightFinMat S) x := by
  rw [diagMultiplierFun, DoubleCentralizer.coe_ofCentral_snd]

/-- The diagonal multiplier homomorphism $I_\infty : \mathcal{A}^{\mathbb{N}} \to \mathcal{M}(
\mathcal{A} \otimes \mathcal{K}(\ell_2))$ sending $(a_n)_{n \in \mathbb{N}}$ to $(L_S, R_S)$
with $L_S(x \otimes e_{n,m}) = a_n x \otimes e_{n,m}$ and $R_S(x \otimes e_{n,m}) = x a_m \otimes
e_{n,m}$. -/
noncomputable def diagMultiplier (A : Type*) [NonUnitalCStarAlgebra A] :
    lp (fun _ : ℕ => A) ⊤ →⋆ₙₐ[ℂ] 𝓜(ℂ, CompactStabilization A) where
  toFun := diagMultiplierFun A
  map_smul' c S := by
    refine DoubleCentralizer.ext_fst fun x ↦ ?_
    simp only [DoubleCentralizer.smul_fst, smul_apply, diagMultiplierFun_fst, MonoidHom.id_apply]
    induction x using UniformSpace.Completion.induction_on with
    | hp =>
      exact isClosed_eq UniformSpace.Completion.continuous_extension
        ((continuous_const_smul c).comp UniformSpace.Completion.continuous_extension)
    | ih X =>
      have huc1 := (uniformContinuous_ofFinMat A).comp (uniformContinuous_leftFinMat (c • S))
      have huc2 := (uniformContinuous_ofFinMat A).comp (uniformContinuous_leftFinMat S)
      rw [UniformSpace.Completion.extension_coe huc1, UniformSpace.Completion.extension_coe huc2]
      dsimp [Function.comp_def]
      rw [← map_smul]
      congr 1; ext i j; simp [leftFinMat_apply, smul_mul_assoc]
  map_zero' := by
    refine DoubleCentralizer.ext_fst fun x ↦ ?_
    simp only [DoubleCentralizer.zero_fst, zero_apply, diagMultiplierFun_fst]
    induction x using UniformSpace.Completion.induction_on with
    | hp => exact isClosed_eq UniformSpace.Completion.continuous_extension continuous_const
    | ih X =>
      have huc := (uniformContinuous_ofFinMat A).comp
        (uniformContinuous_leftFinMat (0 : lp (fun _ : ℕ => A) ⊤))
      rw [UniformSpace.Completion.extension_coe huc]
      dsimp [Function.comp_def]
      have h0 : leftFinMat (0 : lp (fun _ : ℕ => A) ⊤) X = 0 := by
        ext i j; simp [leftFinMat_apply]
      rw [h0, map_zero]
  map_add' S₁ S₂ := by
    refine DoubleCentralizer.ext_fst fun x ↦ ?_
    simp only [DoubleCentralizer.add_fst, add_apply, diagMultiplierFun_fst]
    induction x using UniformSpace.Completion.induction_on with
    | hp =>
      exact isClosed_eq UniformSpace.Completion.continuous_extension
        (UniformSpace.Completion.continuous_extension.add
          UniformSpace.Completion.continuous_extension)
    | ih X =>
      have huc := (uniformContinuous_ofFinMat A).comp (uniformContinuous_leftFinMat (S₁ + S₂))
      have huc1 := (uniformContinuous_ofFinMat A).comp (uniformContinuous_leftFinMat S₁)
      have huc2 := (uniformContinuous_ofFinMat A).comp (uniformContinuous_leftFinMat S₂)
      rw [UniformSpace.Completion.extension_coe huc, UniformSpace.Completion.extension_coe huc1,
        UniformSpace.Completion.extension_coe huc2]
      dsimp [Function.comp_def]
      rw [← map_add]
      congr 1; ext i j; simp [leftFinMat_apply, add_mul]
  map_mul' S₁ S₂ := by
    refine DoubleCentralizer.ext_fst fun x ↦ ?_
    simp only [DoubleCentralizer.mul_fst, mul_apply_eq_comp, diagMultiplierFun_fst]
    induction x using UniformSpace.Completion.induction_on with
    | hp =>
      exact isClosed_eq UniformSpace.Completion.continuous_extension
        (UniformSpace.Completion.continuous_extension.comp
          UniformSpace.Completion.continuous_extension)
    | ih X =>
      have huc := (uniformContinuous_ofFinMat A).comp (uniformContinuous_leftFinMat (S₁ * S₂))
      have huc1 := (uniformContinuous_ofFinMat A).comp (uniformContinuous_leftFinMat S₁)
      have huc2 := (uniformContinuous_ofFinMat A).comp (uniformContinuous_leftFinMat S₂)
      rw [UniformSpace.Completion.extension_coe huc, UniformSpace.Completion.extension_coe huc2]
      change CompactStabilization.ofFinMat A (leftFinMat (S₁ * S₂) X) =
        UniformSpace.Completion.extension (CompactStabilization.ofFinMat A ∘ leftFinMat S₁)
          ((leftFinMat S₂ X : FinMat A) : CompactStabilization A)
      rw [UniformSpace.Completion.extension_coe huc1]
      dsimp [Function.comp_def]
      congr 1; ext i j; simp [leftFinMat_apply, mul_assoc]
  map_star' S := by
    refine DoubleCentralizer.ext_fst fun x ↦ ?_
    simp only [DoubleCentralizer.star_fst, diagMultiplierFun_fst, diagMultiplierFun_snd]
    induction x using UniformSpace.Completion.induction_on with
    | hp =>
      exact isClosed_eq UniformSpace.Completion.continuous_extension
        (continuous_star.comp
          (UniformSpace.Completion.continuous_extension.comp continuous_star))
    | ih X =>
      have huc := (uniformContinuous_ofFinMat A).comp (uniformContinuous_leftFinMat (star S))
      have hucR := (uniformContinuous_ofFinMat A).comp (uniformContinuous_rightFinMat S)
      rw [UniformSpace.Completion.extension_coe huc, ← UniformSpace.Completion.coe_star,
        UniformSpace.Completion.extension_coe hucR]
      dsimp [Function.comp_def]
      rw [← map_star]
      congr 1; ext i j; simp [leftFinMat_apply, rightFinMat_apply, star_mul]

@[simp]
lemma diagMultiplier_fst_single {A : Type*} [NonUnitalCStarAlgebra A]
    (S : lp (fun _ : ℕ => A) ⊤) (i j : ℕ) (x : A) :
    (diagMultiplier A S).fst (CompactStabilization.single A i j x) =
      CompactStabilization.single A i j (S i * x) := by
  have huc := (uniformContinuous_ofFinMat A).comp (uniformContinuous_leftFinMat S)
  change (diagMultiplierFun A S).fst
      ((FinMat.single i j x : FinMat A) : CompactStabilization A) = _
  rw [diagMultiplierFun_fst, UniformSpace.Completion.extension_coe huc]
  dsimp [Function.comp_def]
  rw [leftFinMat_single]
  rfl

@[simp]
lemma diagMultiplier_snd_single {A : Type*} [NonUnitalCStarAlgebra A]
    (S : lp (fun _ : ℕ => A) ⊤) (i j : ℕ) (x : A) :
    (diagMultiplier A S).snd (CompactStabilization.single A i j x) =
      CompactStabilization.single A i j (x * S j) := by
  have huc := (uniformContinuous_ofFinMat A).comp (uniformContinuous_rightFinMat S)
  change (diagMultiplierFun A S).snd
      ((FinMat.single i j x : FinMat A) : CompactStabilization A) = _
  rw [diagMultiplierFun_snd, UniformSpace.Completion.extension_coe huc]
  dsimp [Function.comp_def]
  rw [rightFinMat_single]
  rfl

private lemma norm_compactStabilization_single {A : Type*} [NonUnitalCStarAlgebra A]
    (i j : ℕ) (a : A) : ‖CompactStabilization.single A i j a‖ = ‖a‖ := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  let _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  have hsingle : CompactStabilization.single A i j a =
      CompactStabilization.ofFinMat A (FinMat.single i j a) := rfl
  have hbd_def : (FinMat.single i j a).bound =
      (FinMat.single i j a).toFinsupp.support.sup fun p ↦ max p.1 p.2 + 1 := rfl
  rw [hsingle, CompactStabilization.norm_ofFinMat]
  by_cases ha : a = 0
  · subst ha; simp [FinMat.single_zero]
  have hsupp : (FinMat.single i j a).toFinsupp.support = {(i, j)} := by
    ext p; simp [FinMat.single_toFinsupp, ha]
  have hbd : (FinMat.single i j a).bound = max i j + 1 := by
    rw [hbd_def, hsupp, Finset.sup_singleton]
  change ‖(FinMat.single i j a).toMatrix (FinMat.single i j a).bound‖ = ‖a‖
  rw [hbd]
  have hmat : (FinMat.single i j a).toMatrix (max i j + 1) =
      singleCStarMat ⟨i, by omega⟩ ⟨j, by omega⟩ a := by
    ext r s
    simp only [FinMat.toMatrix_apply, FinMat.single_toFinsupp, Finsupp.single_apply,
      singleCStarMat_apply, Fin.ext_iff]
    by_cases hri : r.1 = i <;> by_cases hsj : s.1 = j
    · simp [hri, hsj]
    · simp [hri, hsj, Ne.symm hsj]
    · simp [hri, Ne.symm hri]
    · simp [hri, Ne.symm hri]
  rw [hmat, norm_singleCStarMat]

/-- The diagonal multiplier homomorphism $I_\infty$ is injective. -/
theorem diagMultiplier_injective (A : Type*) [NonUnitalCStarAlgebra A] :
    Function.Injective (diagMultiplier A) := by
  rw [injective_iff_map_eq_zero]
  intro S hS
  ext n
  have h0 : (diagMultiplier A S).fst (CompactStabilization.single A n n (star (S n))) = 0 := by
    rw [hS]; rfl
  rw [diagMultiplier_fst_single] at h0
  have hmul0 : S n * star (S n) = 0 := by
    have hnorm := congrArg norm h0
    rw [norm_compactStabilization_single, norm_zero, norm_eq_zero] at hnorm
    exact hnorm
  have hsq : ‖S n‖ ^ 2 = 0 := by
    rw [sq, ← CStarRing.norm_self_mul_star, hmul0, norm_zero]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- A bounded sequence $S \in \mathcal{A}^{\mathbb{N}}$ maps into $\mathcal{A} \otimes
\mathcal{K}(\ell_2)$ under $I_\infty$ if and only if $S \in \bigoplus_{\mathrm{Fin}} \mathcal{A}$.
-/
theorem diagMultiplier_mem_coronaIdeal_iff {A : Type*} [NonUnitalCStarAlgebra A]
    (S : lp (fun _ : ℕ => A) ⊤) :
    diagMultiplier A S ∈ coronaIdeal (CompactStabilization A) ↔
      S ∈ reducedIdeal (fun _ : ℕ => A) (Order.Ideal.finiteIdeal ℕ) := by
  classical
  constructor
  · rintro ⟨k, hk⟩
    simp only [sub_zero] at hk
    rw [mem_reducedIdeal_iff, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨_, ⟨X, rfl⟩, hX⟩ := Metric.mem_closure_iff.mp
      ((CompactStabilization.denseRange_ofFinMat A) k) (ε / 2) (half_pos hε)
    let N := X.bound
    let S' : lp (fun _ : ℕ => A) ⊤ :=
      ⟨fun n => if n < N then S n else 0,
        memℓp_infty ⟨‖S‖, by
          rintro _ ⟨n, rfl⟩
          dsimp only
          split_ifs
          · exact lp.norm_apply_le_norm ENNReal.top_ne_zero S n
          · simp⟩⟩
    have hS'_mem :
        S' ∈ {b : lp (fun _ : ℕ => A) ⊤ | {n : ℕ | b n ≠ 0} ∈ Order.Ideal.finiteIdeal ℕ} := by
      rw [Set.mem_ofPred_eq, Order.Ideal.mem_finiteIdeal_iff]
      refine (Set.finite_lt_nat N).subset fun n hn ↦ ?_
      simp only [Set.mem_ofPred_eq, S', ne_eq] at hn ⊢
      by_contra hlt
      simp [hlt] at hn
    refine ⟨S', hS'_mem, ?_⟩
    rw [dist_eq_norm]
    refine (lp.norm_le_of_forall_le (half_pos hε).le fun n ↦ ?_).trans_lt (half_lt_self hε)
    simp only [lp.coeFn_sub, Pi.sub_apply, S']
    split_ifs with hn
    · simp [(half_pos hε).le]
    · rw [sub_zero]
      by_cases hSn : S n = 0
      · simp [hSn, (half_pos hε).le]
      have hSn_pos : 0 < ‖S n‖ := norm_pos_iff.mpr hSn
      let x : A := (‖S n‖⁻¹ : ℂ) • star (S n)
      have hx_norm : ‖x‖ = 1 := by
        simp [x, norm_smul, inv_mul_cancel₀ hSn_pos.ne']
      have hsingle_nx : CompactStabilization.single A n n x =
          CompactStabilization.ofFinMat A (FinMat.single n n x) := rfl
      have hX_mul :
          CompactStabilization.ofFinMat A X * CompactStabilization.single A n n x = 0 := by
        rw [hsingle_nx, ← map_mul]
        suffices X * FinMat.single n n x = 0 by rw [this, map_zero]
        refine FinMat.ext fun r s ↦ ?_
        let M := max X.bound (n + 1)
        have hXM : X.bound ≤ M := le_max_left _ _
        have hSM : (FinMat.single n n x).bound ≤ M := by
          refine Finset.sup_le fun p hp ↦ ?_
          have hne := Finsupp.mem_support_iff.mp hp
          rw [FinMat.single_toFinsupp, Finsupp.single_apply] at hne
          by_cases hp' : (n, n) = p
          · subst hp'; omega
          · exact (hne (by simp [hp'])).elim
        by_cases hrs : r < M ∧ s < M
        · have hentry := congrFun (congrFun (FinMat.toMatrix_mul hXM hSM) ⟨r, hrs.1⟩) ⟨s, hrs.2⟩
          simp only [FinMat.toMatrix_apply, CStarMatrix.mul_apply, FinMat.single_toFinsupp,
            Finsupp.single_apply] at hentry
          rw [hentry]
          exact Finset.sum_eq_zero fun c _ ↦ by
            by_cases hc : n = c.1 ∧ n = s
            · have hnot : ¬ (r < X.bound ∧ c.1 < X.bound) := fun h ↦ hn (hc.1 ▸ h.2)
              rw [FinMat.eq_zero_of_bound_le le_rfl hnot, zero_mul]
            · simp [hc]
        · exact FinMat.eq_zero_of_bound_le ((FinMat.bound_mul_le _ _).trans (max_le hXM hSM)) hrs
      have hk_mul : (k : 𝓜(ℂ, CompactStabilization A)).fst (CompactStabilization.single A n n x) =
          CompactStabilization.single A n n (S n * x) := by
        rw [hk, diagMultiplier_fst_single]
      have hSn_eq : ‖S n‖ = ‖S n * x‖ := by
        have hmul : S n * x = (‖S n‖⁻¹ : ℂ) • (S n * star (S n)) := by
          simp [x, mul_smul_comm]
        rw [hmul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hSn_pos.le,
          CStarRing.norm_self_mul_star, ← mul_assoc, inv_mul_cancel₀ hSn_pos.ne', one_mul]
      have hcoe_eq : (((k - CompactStabilization.ofFinMat A X) *
          CompactStabilization.single A n n x : CompactStabilization A) :
          𝓜(ℂ, CompactStabilization A)) =
          (CompactStabilization.single A n n (S n * x) : 𝓜(ℂ, CompactStabilization A)) := by
        rw [sub_mul, hX_mul, sub_zero, DoubleCentralizer.coe_mul (𝕜 := ℂ),
          DoubleCentralizer.mul_coe_eq_coe_fst (𝕜 := ℂ), hk_mul]
      have hsingle_eq : (k - CompactStabilization.ofFinMat A X) *
          CompactStabilization.single A n n x = CompactStabilization.single A n n (S n * x) :=
        DoubleCentralizer.coe_injective (𝕜 := ℂ) hcoe_eq
      calc ‖S n‖ = ‖S n * x‖ := hSn_eq
        _ = ‖CompactStabilization.single A n n (S n * x)‖ :=
            (norm_compactStabilization_single n n _).symm
        _ = ‖(k - CompactStabilization.ofFinMat A X) * CompactStabilization.single A n n x‖ := by
            rw [hsingle_eq]
        _ ≤ ‖k - CompactStabilization.ofFinMat A X‖ * ‖CompactStabilization.single A n n x‖ :=
            norm_mul_le _ _
        _ ≤ (ε / 2) * 1 := by
            rw [norm_compactStabilization_single, hx_norm, ← dist_eq_norm]
            exact mul_le_mul hX.le le_rfl zero_le_one (half_pos hε).le
        _ = ε / 2 := mul_one _
  · intro hS
    rw [mem_reducedIdeal_iff] at hS
    have hpre : IsClosed ((diagMultiplier A) ⁻¹' (coronaIdeal (CompactStabilization A) :
        Set 𝓜(ℂ, CompactStabilization A))) :=
      (isClosed_coronaIdeal (CompactStabilization A)).preimage (map_continuous (diagMultiplier A))
    refine closure_minimal (fun S₀ hS₀ ↦ ?_) hpre hS
    have hfin : {n : ℕ | S₀ n ≠ 0}.Finite := (Order.Ideal.mem_finiteIdeal_iff _).mp hS₀
    let s := hfin.toFinset
    let k : CompactStabilization A := ∑ n ∈ s, CompactStabilization.single A n n (S₀ n)
    refine ⟨k, DoubleCentralizer.ext_fst fun x ↦ ?_⟩
    simp only [sub_zero, diagMultiplier, NonUnitalStarAlgHom.coe_mk, diagMultiplierFun_fst]
    induction x using UniformSpace.Completion.induction_on with
    | hp =>
      exact isClosed_eq (continuous_const.mul continuous_id)
        UniformSpace.Completion.continuous_extension
    | ih X =>
      have huc := (uniformContinuous_ofFinMat A).comp (uniformContinuous_leftFinMat S₀)
      rw [UniformSpace.Completion.extension_coe huc]
      dsimp [Function.comp_def]
      change k * CompactStabilization.ofFinMat A X =
        CompactStabilization.ofFinMat A (leftFinMat S₀ X)
      have hleft : leftFinMat S₀ X =
          ∑ p ∈ X.toFinsupp.support, FinMat.single p.1 p.2 (S₀ p.1 * X.toFinsupp p) := by
        ext i j
        have hsum : ∀ (t : Finset (ℕ × ℕ)) (f : ℕ × ℕ → FinMat A),
            (∑ p ∈ t, f p).toFinsupp (i, j) = ∑ p ∈ t, (f p).toFinsupp (i, j) := fun t f ↦ by
          induction t using Finset.cons_induction with
          | empty => simp
          | cons a u ha ih =>
            rw [Finset.sum_cons, Finset.sum_cons, FinMat.add_toFinsupp, Finsupp.add_apply, ih]
        rw [hsum, leftFinMat_apply]
        by_cases hmem : (i, j) ∈ X.toFinsupp.support
        · rw [Finset.sum_eq_single (i, j)]
          · simp
          · intro p _ hp; simp [hp]
          · intro h; exact (h hmem).elim
        · have hX0 : X.toFinsupp (i, j) = 0 := Finsupp.notMem_support_iff.mp hmem
          rw [hX0, mul_zero]
          exact (Finset.sum_eq_zero fun p hp ↦ by
            have hne : p ≠ (i, j) := fun h ↦ hmem (h ▸ hp)
            simp [hne]).symm
      rw [hleft, map_sum]
      conv_lhs => rw [FinMat.sum_single X]
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      change k * CompactStabilization.single A p.1 p.2 (X.toFinsupp p) =
        CompactStabilization.single A p.1 p.2 (S₀ p.1 * X.toFinsupp p)
      dsimp [k]
      rw [Finset.sum_mul]
      by_cases hp1 : p.1 ∈ s
      · rw [Finset.sum_eq_single p.1]
        · rw [CompactStabilization.single_mul_single]; simp
        · intro n _ hnp
          rw [CompactStabilization.single_mul_single]; simp [hnp]
        · intro h; exact (h hp1).elim
      · have hS0p : S₀ p.1 = 0 := not_not.mp fun hne ↦ hp1 (hfin.mem_toFinset.mpr hne)
        rw [hS0p, zero_mul, CompactStabilization.single_zero]
        exact Finset.sum_eq_zero fun n hn ↦ by
          have hne : n ≠ p.1 := fun heq ↦ hp1 (heq ▸ hn)
          rw [CompactStabilization.single_mul_single]; simp [hne]

/-- **Lemma `\label{blablabla_embedding}`**: for every non-unital $C^*$-algebra $\mathcal{A}$,
the reduced product $\mathcal{A}^{\mathbb{N}} / \bigoplus_{\mathrm{Fin}} \mathcal{A}$ embeds
into the corona algebra $\mathcal{Q}(\mathcal{A} \otimes \mathcal{K}(\ell_2))$. -/
theorem exists_emb_seqModFin_coronaStabilization (A : Type*) [NonUnitalCStarAlgebra A] :
    ∃ J : ((lp (fun _ : ℕ => A) ⊤) ⧸
      reducedIdeal (fun _ : ℕ => A) (Order.Ideal.finiteIdeal ℕ)) →⋆ₙₐ[ℂ]
      CoronaAlgebra (CompactStabilization A),
      Function.Injective J := by
  let π := TwoSidedIdeal.Quotient.mkStarAlgHom (coronaIdeal (CompactStabilization A))
  let φ : lp (fun _ : ℕ => A) ⊤ →⋆ₙₐ[ℂ] CoronaAlgebra (CompactStabilization A) :=
    π.comp (diagMultiplier A)
  have hker : TwoSidedIdeal.ker φ =
      reducedIdeal (fun _ : ℕ => A) (Order.Ideal.finiteIdeal ℕ) := by
    ext S
    rw [TwoSidedIdeal.mem_ker]
    dsimp [φ, π]
    rw [TwoSidedIdeal.Quotient.mkStarAlgHom_apply, TwoSidedIdeal.Quotient.eq_zero_iff_mem]
    exact diagMultiplier_mem_coronaIdeal_iff S
  refine ⟨TwoSidedIdeal.Quotient.liftStarAlgHom
    (reducedIdeal (fun _ : ℕ => A) (Order.Ideal.finiteIdeal ℕ)) φ
    (fun _ hS ↦ (TwoSidedIdeal.mem_ker φ).mp (hker ▸ hS)), ?_⟩
  exact TwoSidedIdeal.Quotient.liftStarAlgHom_injective_of_ker_le _ hker.le

end CoronaStabilizationEmbedding

end Papers.arxiv_2412_11191
