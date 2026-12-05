module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dipnit Biswas, Irfan Habib, R. Venkatesh,
   "On the characterization of chordal graphs using Horn hypergeometric series",
   arXiv:2406.02244v2, https://arxiv.org/abs/2406.02244, DOI:
   https://doi.org/10.1007/s40993-024-00612-8. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.RingTheory.Binomial
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Rat.Cast.CharZero
public import PaperLib.RingTheory.MvPowerSeries.Binomial
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import PaperLib.Combinatorics.SimpleGraph.ChromaticPolynomial
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Data.Nat.Choose.Basic

/-!
# Core Definitions for Chordal / PEO Graphs and Horn Hypergeometric Series

Core mathematical definitions and basic API for Biswas–Habib–Venkatesh (`arXiv:2406.02244v2`):
multi-variate and univariate independence power series, Horn hypergeometric power series,
proper vertex multi-colorings, ordered independent-set partitions, generalized chromatic
polynomials, clique blowups, perfect elimination orderings on arbitrary (possibly countably
infinite) simple graphs, and standard graph families (`infPathGraph`, `infStarGraph`, and the
counterexample graph `kInftySubEdge`).

## Main declarations

* `mvIndepSeries`, `mvIndepSeriesAlt`, `uniIndepSeries`, `mvIndepSeriesPow`, `mvIndepSeriesAltPow`
* `IsHornHypergeometric`, `IsHornHypergeometricSubset`
* `MultiColoring`, `IndepPartition`, `generalizedChromaticPoly`, `polyChoose`
* `cliqueBlowup`
* `IsPEOOrdering`, `IsPEOGraph`
* `infPathGraph`, `infStarGraph`, `kInftySubEdge`
-/

public section

namespace Papers.arxiv_2406_02244

open scoped BigOperators
open SimpleGraph

/-! ### Standard Graph Families -/

/-- The countably infinite path graph $P_\infty$ on $\mathbb{N}$ with edges $\{i, i+1\}$. -/
def infPathGraph : SimpleGraph ℕ where
  Adj i j := i + 1 = j ∨ j + 1 = i
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

/-- Adjacency characterization for `infPathGraph`. -/
@[simp]
theorem infPathGraph_adj {i j : ℕ} : infPathGraph.Adj i j ↔ i + 1 = j ∨ j + 1 = i := by
  rfl

/-- The countably infinite star graph $S_\infty$ on $\mathbb{N}$ centered at vertex `0`. -/
def infStarGraph : SimpleGraph ℕ :=
  SimpleGraph.starGraph (0 : ℕ)

/-- Adjacency characterization for `infStarGraph`. -/
@[simp]
theorem infStarGraph_adj {i j : ℕ} : infStarGraph.Adj i j ↔ i ≠ j ∧ (i = 0 ∨ j = 0) :=
  SimpleGraph.starGraph_adj

/-- The countably infinite complete graph on $\mathbb{N}$ minus the single edge $\{0, 1\}$.
This countable graph is chordal and satisfies Horn hypergeometricity without being a PEO-graph,
separating chordality from PEO-graphs on infinite vertex sets. -/
def kInftySubEdge : SimpleGraph ℕ where
  Adj u v := u ≠ v ∧ ¬ ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0))
  symm := ⟨fun _ _ h =>
    ⟨h.1.symm, fun h' => h.2 (h'.elim (fun ⟨a, b⟩ => Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ => Or.inl ⟨b, a⟩))⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Adjacency characterization for `kInftySubEdge`. -/
@[simp]
theorem kInftySubEdge_adj {u v : ℕ} :
    kInftySubEdge.Adj u v ↔ u ≠ v ∧ ¬ ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)) := by
  rfl

/-! ### Clique Blowup (Join of a Graph with Respect to a Multiplicity Vector) -/

/-- The clique blowup $\mathcal{G}(\mathbf{m})$ of a simple graph $\mathcal{G}$ with respect to
a finitely supported multiplicity tuple $\mathbf{m} : I \to_0 \mathbb{N}$ (`arXiv:2406.02244v2`,
Section 2.4), defined via canonical graph substitution `SimpleGraph.subst` of complete graphs `⊤`
of size $m_i$ into the induced subgraph on $\mathrm{supp}(\mathbf{m})$. -/
def cliqueBlowup {I : Type*} (G : SimpleGraph I) (m : I →₀ ℕ) :
    SimpleGraph (Σ i : m.support, Fin (m i.1)) :=
  (G.induce (m.support : Set I)).subst fun i => (⊤ : SimpleGraph (Fin (m i.1)))

/-- Adjacency characterization for `cliqueBlowup`. -/
@[simp]
theorem cliqueBlowup_adj {I : Type*} {G : SimpleGraph I} {m : I →₀ ℕ}
    {x y : Σ i : m.support, Fin (m i.1)} :
    (cliqueBlowup G m).Adj x y ↔ (x.1 = y.1 ∧ x.2.val ≠ y.2.val) ∨ G.Adj x.1.1 y.1.1 := by
  rw [cliqueBlowup, SimpleGraph.subst_adj]
  constructor
  · rintro (⟨h, hadj⟩ | ⟨_, hadj⟩)
    · rcases x with ⟨xi, xv⟩
      rcases y with ⟨yi, yv⟩
      dsimp at h hadj
      subst h
      exact Or.inl ⟨rfl, fun hv => hadj (Fin.ext hv)⟩
    · exact Or.inr hadj
  · rintro (⟨h, hne⟩ | hadj)
    · rcases x with ⟨xi, xv⟩
      rcases y with ⟨yi, yv⟩
      dsimp at h hne
      subst h
      exact Or.inl ⟨rfl, fun hv => hne (congrArg Fin.val hv)⟩
    · exact Or.inr ⟨fun h => G.loopless.irrefl _ (h ▸ hadj), hadj⟩

/-! ### Perfect Elimination Ordering and PEO-Graphs -/

/-- A binary relation `r` on the vertex set `I` of `G` is a perfect elimination ordering
(`arXiv:2406.02244v2`, Section 2.6) if `r` is a well-ordering of `I` and for every $k \in I$,
the set $\{i \in I : r\, i\, k \land G.\mathrm{Adj}\, i\, k\}$ of earlier neighbors of $k$ is
finite and forms a clique in `G`. -/
def IsPEOOrdering {I : Type*} (G : SimpleGraph I) (r : I → I → Prop) : Prop :=
  IsWellOrder I r ∧
    ∀ k : I, {i : I | r i k ∧ G.Adj i k}.Finite ∧ G.IsClique {i : I | r i k ∧ G.Adj i k}

/-- Definitional expansion of `IsPEOOrdering`. -/
theorem isPEOOrdering_def {I : Type*} (G : SimpleGraph I) (r : I → I → Prop) :
    IsPEOOrdering G r =
      (IsWellOrder I r ∧
        ∀ k : I, {i : I | r i k ∧ G.Adj i k}.Finite ∧ G.IsClique {i : I | r i k ∧ G.Adj i k}) := by
  rfl

/-- Logical characterization of `IsPEOOrdering`. -/
@[simp]
theorem isPEOOrdering_iff {I : Type*} {G : SimpleGraph I} {r : I → I → Prop} :
    IsPEOOrdering G r ↔
      IsWellOrder I r ∧
        ∀ k : I, {i : I | r i k ∧ G.Adj i k}.Finite ∧ G.IsClique {i : I | r i k ∧ G.Adj i k} := by
  rfl

/-- A simple graph `G` is a $PEO$-graph (`arXiv:2406.02244v2`, Section 2.6) if its vertex set
admits a perfect elimination ordering. -/
def IsPEOGraph {I : Type*} (G : SimpleGraph I) : Prop :=
  ∃ r : I → I → Prop, IsPEOOrdering G r

/-- Definitional expansion of `IsPEOGraph`. -/
theorem isPEOGraph_def {I : Type*} (G : SimpleGraph I) :
    IsPEOGraph G = ∃ r : I → I → Prop, IsPEOOrdering G r := by
  rfl

/-- Logical characterization of `IsPEOGraph`. -/
@[simp]
theorem isPEOGraph_iff {I : Type*} {G : SimpleGraph I} :
    IsPEOGraph G ↔ ∃ r : I → I → Prop, IsPEOOrdering G r := by
  rfl

/-! ### Independence Power Series and Binomial Powers -/

/-- The multi-variate independence polynomial (as a formal power series in $R = F[[x_i : i \in I]]$)
of a simple graph `G` (`arXiv:2406.02244v2`, Section 1 and Section 2.2):
$$I(\mathcal{G}, \mathbf{x}) = \sum_{S \in \mathcal{I}(\mathcal{G})} \prod_{i \in S} x_i.$$ -/
noncomputable def mvIndepSeries {I : Type*} (F : Type*) [CommRing F] (G : SimpleGraph I) :
    MvPowerSeries I F :=
  fun m =>
    @ite F ((∀ i, m i ≤ 1) ∧ G.IsIndepSet (m.support : Set I)) (Classical.propDecidable _) 1 0

/-- Coefficient formula for `mvIndepSeries`. -/
@[simp]
theorem coeff_mvIndepSeries {I : Type*} (F : Type*) [CommRing F] (G : SimpleGraph I)
    (m : I →₀ ℕ) :
    MvPowerSeries.coeff m (mvIndepSeries F G) =
      @ite F ((∀ i, m i ≤ 1) ∧ G.IsIndepSet (m.support : Set I))
        (Classical.propDecidable _) 1 0 := by
  rfl

/-- Constant term of `mvIndepSeries` is `1`. -/
@[simp]
theorem constantCoeff_mvIndepSeries {I : Type*} (F : Type*) [CommRing F] (G : SimpleGraph I) :
    MvPowerSeries.constantCoeff (mvIndepSeries F G) = 1 := by
  change MvPowerSeries.coeff 0 (mvIndepSeries F G) = 1
  rw [coeff_mvIndepSeries]
  simp [SimpleGraph.isIndepSet_iff]

/-- Constant term of `mvIndepSeries F G - 1` is `0`. -/
@[simp]
theorem constantCoeff_mvIndepSeries_sub_one {I : Type*} (F : Type*) [CommRing F]
    (G : SimpleGraph I) :
    MvPowerSeries.constantCoeff (mvIndepSeries F G - 1) = 0 := by
  simp [map_sub, constantCoeff_mvIndepSeries]

/-- The alternating multi-variate independence series
$$I(\mathcal{G}, -\mathbf{x}) = \sum_{S \in \mathcal{I}(\mathcal{G})} (-1)^{|S|}
\prod_{i \in S} x_i,$$
matching the sign convention used in Arunkumar–Kus–Venkatesh (2018) and
Radchenko–Villegas (2021). -/
noncomputable def mvIndepSeriesAlt {I : Type*} (F : Type*) [CommRing F] (G : SimpleGraph I) :
    MvPowerSeries I F :=
  fun m =>
    @ite F ((∀ i, m i ≤ 1) ∧ G.IsIndepSet (m.support : Set I)) (Classical.propDecidable _)
      ((-1 : F) ^ m.support.card) 0

/-- Coefficient formula for `mvIndepSeriesAlt`. -/
@[simp]
theorem coeff_mvIndepSeriesAlt {I : Type*} (F : Type*) [CommRing F] (G : SimpleGraph I)
    (m : I →₀ ℕ) :
    MvPowerSeries.coeff m (mvIndepSeriesAlt F G) =
      @ite F ((∀ i, m i ≤ 1) ∧ G.IsIndepSet (m.support : Set I)) (Classical.propDecidable _)
        ((-1 : F) ^ m.support.card) 0 := by
  rfl

/-- Constant term of `mvIndepSeriesAlt` is `1`. -/
@[simp]
theorem constantCoeff_mvIndepSeriesAlt {I : Type*} (F : Type*) [CommRing F] (G : SimpleGraph I) :
    MvPowerSeries.constantCoeff (mvIndepSeriesAlt F G) = 1 := by
  change MvPowerSeries.coeff 0 (mvIndepSeriesAlt F G) = 1
  rw [coeff_mvIndepSeriesAlt]
  simp [SimpleGraph.isIndepSet_iff]

/-- Constant term of `mvIndepSeriesAlt F G - 1` is `0`. -/
@[simp]
theorem constantCoeff_mvIndepSeriesAlt_sub_one {I : Type*} (F : Type*) [CommRing F]
    (G : SimpleGraph I) :
    MvPowerSeries.constantCoeff (mvIndepSeriesAlt F G - 1) = 0 := by
  simp [map_sub, constantCoeff_mvIndepSeriesAlt]

/-- The one-variable independence power series $I(\mathcal{G}, t) = \sum_{k \ge 0} a_k t^k$
in `PowerSeries F`, where $a_k$ is the number of independent subsets of cardinality $k$
(well-defined whenever every $a_k$ is finite, in particular for finite graphs). -/
noncomputable def uniIndepSeries {I : Type*} (F : Type*) [CommRing F] (G : SimpleGraph I) :
    PowerSeries F :=
  PowerSeries.mk fun k =>
    (Nat.card {S : Finset I // G.IsIndepSet (S : Set I) ∧ S.card = k} : F)

/-- Coefficient formula for `uniIndepSeries`. -/
@[simp]
theorem coeff_uniIndepSeries {I : Type*} (F : Type*) [CommRing F] (G : SimpleGraph I) (k : ℕ) :
    PowerSeries.coeff k (uniIndepSeries F G) =
      (Nat.card {S : Finset I // G.IsIndepSet (S : Set I) ∧ S.card = k} : F) := by
  simp [uniIndepSeries]

/-- Falling-factorial characterization of `Ring.choose` over any characteristic-zero field `F`. -/
theorem ringChoose_eq_descPochhammer_div {F : Type*} [Field F] [CharZero F] (q : F) (k : ℕ) :
    Ring.choose q k = (descPochhammer F k).eval q / (k.factorial : F) := by
  rw [Ring.choose_eq_smul, smul_eq_mul, div_eq_inv_mul]
  congr 1
  induction k with
  | zero => simp
  | succ k ih =>
    rw [descPochhammer_succ_right, descPochhammer_succ_right, Polynomial.smeval_mul,
      Polynomial.eval_mul, ih, Polynomial.smeval_sub, Polynomial.smeval_X,
      ← Polynomial.C_eq_natCast, Polynomial.smeval_C]
    simp

/-- The $q$-th formal power $I(\mathcal{G}, \mathbf{x})^q \in F[[x_i : i \in I]]$ for any
exponent $q$ in a characteristic-zero field `F`, defined via the binomial expansion
$(1 + (I(\mathcal{G}, \mathbf{x}) - 1))^q$ (`arXiv:2406.02244v2`, Section 1 and Section 2.8). -/
noncomputable def mvIndepSeriesPow {I : Type*} {F : Type*} [Field F] [CharZero F]
    (G : SimpleGraph I) (q : F) : MvPowerSeries I F :=
  MvPowerSeries.binomialPow q (mvIndepSeries F G - 1)

/-- Definitional expansion of `mvIndepSeriesPow`. -/
theorem mvIndepSeriesPow_def {I : Type*} {F : Type*} [Field F] [CharZero F]
    (G : SimpleGraph I) (q : F) :
    mvIndepSeriesPow G q = MvPowerSeries.binomialPow q (mvIndepSeries F G - 1) := by
  rfl

/-- The $q$-th formal power $I(\mathcal{G}, -\mathbf{x})^q \in F[[x_i : i \in I]]$ of the
alternating independence series. -/
noncomputable def mvIndepSeriesAltPow {I : Type*} {F : Type*} [Field F] [CharZero F]
    (G : SimpleGraph I) (q : F) : MvPowerSeries I F :=
  MvPowerSeries.binomialPow q (mvIndepSeriesAlt F G - 1)

/-- Definitional expansion of `mvIndepSeriesAltPow`. -/
theorem mvIndepSeriesAltPow_def {I : Type*} {F : Type*} [Field F] [CharZero F]
    (G : SimpleGraph I) (q : F) :
    mvIndepSeriesAltPow G q = MvPowerSeries.binomialPow q (mvIndepSeriesAlt F G - 1) := by
  rfl

/-- Coefficient formula for `mvIndepSeriesPow` as a finite binomial sum. -/
theorem coeff_mvIndepSeriesPow {I : Type*} {F : Type*} [Field F] [CharZero F]
    (G : SimpleGraph I) (q : F) (m : I →₀ ℕ) :
    MvPowerSeries.coeff m (mvIndepSeriesPow G q) =
      ∑ k ∈ Finset.range (m.degree + 1),
        Ring.choose q k * MvPowerSeries.coeff m ((mvIndepSeries F G - 1) ^ k) := by
  rw [mvIndepSeriesPow_def,
    MvPowerSeries.coeff_binomialPow_eq_sum_range (constantCoeff_mvIndepSeries_sub_one F G)]
  simp only [smul_eq_mul]

/-- Coefficient formula for `mvIndepSeriesAltPow` as a finite binomial sum. -/
theorem coeff_mvIndepSeriesAltPow {I : Type*} {F : Type*} [Field F] [CharZero F]
    (G : SimpleGraph I) (q : F) (m : I →₀ ℕ) :
    MvPowerSeries.coeff m (mvIndepSeriesAltPow G q) =
      ∑ k ∈ Finset.range (m.degree + 1),
        Ring.choose q k * MvPowerSeries.coeff m ((mvIndepSeriesAlt F G - 1) ^ k) := by
  rw [mvIndepSeriesAltPow_def,
    MvPowerSeries.coeff_binomialPow_eq_sum_range (constantCoeff_mvIndepSeriesAlt_sub_one F G)]
  simp only [smul_eq_mul]

/-- At integer exponents $q \in \mathbb{Z}$, `mvIndepSeriesPow G (q : F)` coincides with the unit
integer power of `mvIndepSeries F G` in `(MvPowerSeries I F)ˣ`. -/
theorem mvIndepSeriesPow_intCast {I : Type*} {F : Type*} [Field F] [CharZero F]
    (G : SimpleGraph I) (u : (MvPowerSeries I F)ˣ)
    (hu : (u : MvPowerSeries I F) = mvIndepSeries F G) (q : ℤ) :
    mvIndepSeriesPow G (q : F) = ((u ^ q : (MvPowerSeries I F)ˣ) : MvPowerSeries I F) := by
  have hu' : (u : MvPowerSeries I F) = 1 + (mvIndepSeries F G - 1) := by
    rw [hu]; ring
  rw [MvPowerSeries.coe_zpow_eq_binomialPow (constantCoeff_mvIndepSeries_sub_one F G) hu' q]
  ext m
  rw [coeff_mvIndepSeriesPow,
    MvPowerSeries.coeff_binomialPow_eq_sum_range (constantCoeff_mvIndepSeries_sub_one F G)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [zsmul_eq_mul]
  congr 1
  exact (Ring.map_choose (Int.castRingHom F) q k).symm

/-- For $q = 1$, `mvIndepSeriesPow G 1 = mvIndepSeries F G`. -/
@[simp]
theorem mvIndepSeriesPow_one {I : Type*} {F : Type*} [Field F] [CharZero F]
    (G : SimpleGraph I) :
    mvIndepSeriesPow G (1 : F) = mvIndepSeries F G := by
  rw [mvIndepSeriesPow_def,
    MvPowerSeries.binomialPow_one_left (constantCoeff_mvIndepSeries_sub_one F G)]
  ring

/-- Multiplicative inverse identity: `mvIndepSeriesPow G (-1) * mvIndepSeries F G = 1`. -/
theorem mvIndepSeriesPow_neg_one_mul {I : Type*} {F : Type*} [Field F] [CharZero F]
    (G : SimpleGraph I) :
    mvIndepSeriesPow G (-1 : F) * mvIndepSeries F G = 1 := by
  have h1 := MvPowerSeries.binomialPow_neg_mul_self (1 : F)
    (constantCoeff_mvIndepSeries_sub_one F G)
  rw [MvPowerSeries.binomialPow_one_left (constantCoeff_mvIndepSeries_sub_one F G),
    add_sub_cancel] at h1
  exact h1

/-! ### Horn Hypergeometric Power Series -/

/-- A formal power series
$F(\mathbf{x}) = \sum_{\mathbf{m} \ge 0} c_{\mathbf{m}} \mathbf{x}^{\mathbf{m}} \in
F[[x_i : i \in I]]$ is *Horn hypergeometric* (`arXiv:2406.02244v2`, Section 1) if:
1. $c_{\mathbf{m}} \ne 0$ for every finitely supported $\mathbf{m} : I \to_0 \mathbb{N}$;
2. for every finite subset $S \subseteq I$ and every $i \in S$, the ratio
   $c_{\mathbf{m} + \mathbf{e}_i} / c_{\mathbf{m}}$ is a rational function of
   $\{m_j : j \in S\}$ on all $\mathbf{m}$ with $\mathrm{supp}(\mathbf{m}) = S$. -/
def IsHornHypergeometric {I : Type*} {F : Type*} [Field F] (f : MvPowerSeries I F) : Prop :=
  (∀ m : I →₀ ℕ, MvPowerSeries.coeff m f ≠ 0) ∧
    ∀ (S : Finset I), ∀ i ∈ S,
      ∃ P Q : MvPolynomial S F,
        ∀ m : I →₀ ℕ, m.support = S →
          MvPolynomial.eval (fun j : S => (m j.1 : F)) Q ≠ 0 ∧
            MvPowerSeries.coeff (m + Finsupp.single i 1) f / MvPowerSeries.coeff m f =
              MvPolynomial.eval (fun j : S => (m j.1 : F)) P /
                MvPolynomial.eval (fun j : S => (m j.1 : F)) Q

/-- Definitional expansion of `IsHornHypergeometric`. -/
theorem isHornHypergeometric_def {I : Type*} {F : Type*} [Field F] (f : MvPowerSeries I F) :
    IsHornHypergeometric f =
      ((∀ m : I →₀ ℕ, MvPowerSeries.coeff m f ≠ 0) ∧
        ∀ (S : Finset I), ∀ i ∈ S,
          ∃ P Q : MvPolynomial S F,
            ∀ m : I →₀ ℕ, m.support = S →
              MvPolynomial.eval (fun j : S => (m j.1 : F)) Q ≠ 0 ∧
                MvPowerSeries.coeff (m + Finsupp.single i 1) f / MvPowerSeries.coeff m f =
                  MvPolynomial.eval (fun j : S => (m j.1 : F)) P /
                    MvPolynomial.eval (fun j : S => (m j.1 : F)) Q) := by
  rfl

/-- Logical characterization of `IsHornHypergeometric`. -/
theorem isHornHypergeometric_iff {I : Type*} {F : Type*} [Field F] {f : MvPowerSeries I F} :
    IsHornHypergeometric f ↔
      (∀ m : I →₀ ℕ, MvPowerSeries.coeff m f ≠ 0) ∧
        ∀ (S : Finset I), ∀ i ∈ S,
          ∃ P Q : MvPolynomial S F,
            ∀ m : I →₀ ℕ, m.support = S →
              MvPolynomial.eval (fun j : S => (m j.1 : F)) Q ≠ 0 ∧
                MvPowerSeries.coeff (m + Finsupp.single i 1) f / MvPowerSeries.coeff m f =
                  MvPolynomial.eval (fun j : S => (m j.1 : F)) P /
                    MvPolynomial.eval (fun j : S => (m j.1 : F)) Q := by
  rfl

/-- Stronger variant of `IsHornHypergeometric` where the rational function on each finite
subset $S \subseteq I$ is valid on all $\mathbf{m}$ with $\mathrm{supp}(\mathbf{m}) \subseteq S$
(not merely $\mathrm{supp}(\mathbf{m}) = S$). Every chordal graph satisfies this stronger
condition for all $q \notin -\mathbb{Z}_+$. -/
def IsHornHypergeometricSubset {I : Type*} {F : Type*} [Field F] (f : MvPowerSeries I F) :
    Prop :=
  (∀ m : I →₀ ℕ, MvPowerSeries.coeff m f ≠ 0) ∧
    ∀ (S : Finset I), ∀ i ∈ S,
      ∃ P Q : MvPolynomial S F,
        ∀ m : I →₀ ℕ, m.support ⊆ S →
          MvPolynomial.eval (fun j : S => (m j.1 : F)) Q ≠ 0 ∧
            MvPowerSeries.coeff (m + Finsupp.single i 1) f / MvPowerSeries.coeff m f =
              MvPolynomial.eval (fun j : S => (m j.1 : F)) P /
                MvPolynomial.eval (fun j : S => (m j.1 : F)) Q

/-- Definitional expansion of `IsHornHypergeometricSubset`. -/
theorem isHornHypergeometricSubset_def {I : Type*} {F : Type*} [Field F]
    (f : MvPowerSeries I F) :
    IsHornHypergeometricSubset f =
      ((∀ m : I →₀ ℕ, MvPowerSeries.coeff m f ≠ 0) ∧
        ∀ (S : Finset I), ∀ i ∈ S,
          ∃ P Q : MvPolynomial S F,
            ∀ m : I →₀ ℕ, m.support ⊆ S →
              MvPolynomial.eval (fun j : S => (m j.1 : F)) Q ≠ 0 ∧
                MvPowerSeries.coeff (m + Finsupp.single i 1) f / MvPowerSeries.coeff m f =
                  MvPolynomial.eval (fun j : S => (m j.1 : F)) P /
                    MvPolynomial.eval (fun j : S => (m j.1 : F)) Q) := by
  rfl

/-- Logical characterization of `IsHornHypergeometricSubset`. -/
theorem isHornHypergeometricSubset_iff {I : Type*} {F : Type*} [Field F]
    {f : MvPowerSeries I F} :
    IsHornHypergeometricSubset f ↔
      (∀ m : I →₀ ℕ, MvPowerSeries.coeff m f ≠ 0) ∧
        ∀ (S : Finset I), ∀ i ∈ S,
          ∃ P Q : MvPolynomial S F,
            ∀ m : I →₀ ℕ, m.support ⊆ S →
              MvPolynomial.eval (fun j : S => (m j.1 : F)) Q ≠ 0 ∧
                MvPowerSeries.coeff (m + Finsupp.single i 1) f / MvPowerSeries.coeff m f =
                  MvPolynomial.eval (fun j : S => (m j.1 : F)) P /
                    MvPolynomial.eval (fun j : S => (m j.1 : F)) Q := by
  rfl

/-- `IsHornHypergeometricSubset` implies `IsHornHypergeometric`. -/
theorem IsHornHypergeometricSubset.toIsHornHypergeometric {I : Type*} {F : Type*} [Field F]
    {f : MvPowerSeries I F} (hf : IsHornHypergeometricSubset f) :
    IsHornHypergeometric f :=
  ⟨hf.1, fun S i hi =>
    let ⟨P, Q, hPQ⟩ := hf.2 S i hi
    ⟨P, Q, fun m hm => hPQ m hm.subset⟩⟩

/-! ### Multi-Colorings, Independent Partitions, and Generalized Chromatic Polynomials -/

/-- A proper vertex multi-coloring of `G` associated to $\mathbf{m} : I \to_0 \mathbb{N}$
using at most $q$ colors (`arXiv:2406.02244v2`, Section 2.3). -/
@[ext]
structure MultiColoring {I : Type*} (G : SimpleGraph I) (m : I →₀ ℕ) (q : ℕ) where
  /-- Assignment of a finite set of colors in `Fin q` to each vertex. -/
  color : I → Finset (Fin q)
  /-- Each vertex `i` receives exactly `m i` colors. -/
  card_eq : ∀ i : I, (color i).card = m i
  /-- Adjacent vertices receive disjoint color sets. -/
  disjoint_of_adj : ∀ ⦃i j : I⦄, G.Adj i j → Disjoint (color i) (color j)

/-- An ordered $k$-tuple $(P_1, \dots, P_k)$ in $P_k(\mathbf{m}, \mathcal{G})$
(`arXiv:2406.02244v2`, Section 2.3): each $P_r$ is a non-empty finite independent subset of $I$,
and every vertex $i \in I$ belongs to exactly $m_i$ of the sets $P_1, \dots, P_k$. -/
@[ext]
structure IndepPartition {I : Type*} (G : SimpleGraph I) (m : I →₀ ℕ) (k : ℕ) where
  /-- The ordered tuple of color classes. -/
  parts : Fin k → Finset I
  /-- Each part is non-empty. -/
  nonempty : ∀ r : Fin k, (parts r).Nonempty
  /-- Each part is an independent set in `G`. -/
  isIndep : ∀ r : Fin k, G.IsIndepSet (parts r : Set I)
  /-- Each vertex `i` appears in exactly `m i` parts. -/
  count_eq : ∀ i : I, Nat.card {r : Fin k // i ∈ parts r} = m i

/-- Every part of an `IndepPartition G m k` is contained in `m.support`. -/
theorem IndepPartition.parts_subset_support {I : Type*} {G : SimpleGraph I} {m : I →₀ ℕ}
    {k : ℕ} (P : IndepPartition G m k) (r : Fin k) :
    P.parts r ⊆ m.support := by
  intro i hi
  rw [Finsupp.mem_support_iff]
  have hne : Nonempty {s : Fin k // i ∈ P.parts s} := ⟨⟨r, hi⟩⟩
  have hpos : 0 < Nat.card {s : Fin k // i ∈ P.parts s} := Nat.card_pos
  rw [P.count_eq i] at hpos
  omega

/-- `IndepPartition G m k` is empty whenever `k > m.degree` (where `m.degree = ∑ i, m i`). -/
theorem IndepPartition.le_degree {I : Type*} {G : SimpleGraph I} {m : I →₀ ℕ} {k : ℕ}
    (P : IndepPartition G m k) : k ≤ m.degree := by
  classical
  have hsum : ∑ r : Fin k, (P.parts r).card = m.degree := by
    have h1 : ∑ r : Fin k, (P.parts r).card =
        ∑ r : Fin k, ∑ i ∈ m.support, if i ∈ P.parts r then 1 else 0 := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.card_filter]
      congr 1
      ext i
      simp only [Finset.mem_filter]
      exact ⟨fun hi => ⟨P.parts_subset_support r hi, hi⟩, fun h => h.2⟩
    rw [h1, Finset.sum_comm]
    have h2 : ∑ i ∈ m.support, ∑ r : Fin k, (if i ∈ P.parts r then 1 else 0) =
        ∑ i ∈ m.support, m i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.card_filter, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact P.count_eq i
    rw [h2]
    rfl
  have hge : k ≤ ∑ r : Fin k, (P.parts r).card := by
    calc k = ∑ _r : Fin k, 1 := by simp
      _ ≤ ∑ r : Fin k, (P.parts r).card :=
        Finset.sum_le_sum fun r _ => Finset.card_pos.mpr (P.nonempty r)
  omega

/-- `IndepPartition G m k` is finite for every graph `G`, multiplicity `m`, and `k`. -/
instance instFiniteIndepPartition {I : Type*} (G : SimpleGraph I) (m : I →₀ ℕ) (k : ℕ) :
    Finite (IndepPartition G m k) := by
  classical
  let f : IndepPartition G m k → (Fin k → m.support.powerset) :=
    fun P r => ⟨P.parts r, Finset.mem_powerset.mpr (P.parts_subset_support r)⟩
  have hf : Function.Injective f := by
    intro P Q h
    ext r i
    have hr := congrArg (fun g => (g r).1) h
    exact Finset.ext_iff.mp hr i
  exact Finite.of_injective f hf

/-- `MultiColoring G m q` is finite for every graph `G`, multiplicity `m`, and `q`. -/
instance instFiniteMultiColoring {I : Type*} (G : SimpleGraph I) (m : I →₀ ℕ) (q : ℕ) :
    Finite (MultiColoring G m q) := by
  classical
  let f : MultiColoring G m q → (m.support → Finset (Fin q)) :=
    fun τ i => τ.color i.1
  have hf : Function.Injective f := by
    intro τ₁ τ₂ h
    ext i c
    by_cases hi : i ∈ m.support
    · have := congrFun h ⟨i, hi⟩
      exact Finset.ext_iff.mp this c
    · have hm : m i = 0 := Finsupp.notMem_support_iff.mp hi
      have h1 : τ₁.color i = ∅ := Finset.card_eq_zero.mp (by rw [τ₁.card_eq, hm])
      have h2 : τ₂.color i = ∅ := Finset.card_eq_zero.mp (by rw [τ₂.card_eq, hm])
      simp [h1, h2]
  exact Finite.of_injective f hf

/-- The binomial polynomial $\binom{X}{k} = \frac{1}{k!} X(X-1)\cdots(X-k+1) \in \mathbb{Q}[X]$. -/
noncomputable def polyChoose (k : ℕ) : Polynomial ℚ :=
  ((k.factorial : ℚ)⁻¹) • descPochhammer ℚ k

/-- Evaluation of `polyChoose` at any element of a characteristic-zero field `F`. -/
theorem eval_map_polyChoose {F : Type*} [Field F] [CharZero F] (k : ℕ) (q : F) :
    ((polyChoose k).map (Rat.castHom F)).eval q = Ring.choose q k := by
  rw [polyChoose, Polynomial.map_smul, Polynomial.eval_smul, smul_eq_mul,
    descPochhammer_map, ringChoose_eq_descPochhammer_div, div_eq_inv_mul]
  congr 1
  simp [Rat.castHom]

/-- Evaluation of `polyChoose` at a rational number `q`. -/
@[simp]
theorem eval_polyChoose (k : ℕ) (q : ℚ) :
    (polyChoose k).eval q = Ring.choose q k := by
  have h := eval_map_polyChoose (F := ℚ) k q
  simpa using h

/-- Evaluation of `polyChoose` at a natural number `n`. -/
theorem eval_polyChoose_natCast (k n : ℕ) :
    (polyChoose k).eval (n : ℚ) = (n.choose k : ℚ) := by
  rw [eval_polyChoose, Ring.choose_natCast]

/-- The generalized chromatic polynomial $\pi_{\mathcal{G}}^{\mathbf{m}}(q) \in \mathbb{Q}[X]$
(`arXiv:2406.02244v2`, Section 2.3), defined by
$$\pi_{\mathcal{G}}^{\mathbf{m}}(q) = \sum_{k=0}^{|\mathbf{m}|}
  |P_k(\mathbf{m}, \mathcal{G})| \binom{q}{k}.$$ -/
noncomputable def generalizedChromaticPoly {I : Type*} (G : SimpleGraph I) (m : I →₀ ℕ) :
    Polynomial ℚ :=
  ∑ k ∈ Finset.range (m.degree + 1),
    Polynomial.C (Nat.card (IndepPartition G m k) : ℚ) * polyChoose k

/-- Definitional expansion of `generalizedChromaticPoly`. -/
theorem generalizedChromaticPoly_def {I : Type*} (G : SimpleGraph I) (m : I →₀ ℕ) :
    generalizedChromaticPoly G m =
      ∑ k ∈ Finset.range (m.degree + 1),
        Polynomial.C (Nat.card (IndepPartition G m k) : ℚ) * polyChoose k := by
  rfl

/-- Evaluation of `generalizedChromaticPoly` over any characteristic-zero field `F`. -/
theorem eval_map_generalizedChromaticPoly {I : Type*} {F : Type*} [Field F] [CharZero F]
    (G : SimpleGraph I) (m : I →₀ ℕ) (q : F) :
    ((generalizedChromaticPoly G m).map (Rat.castHom F)).eval q =
      ∑ k ∈ Finset.range (m.degree + 1),
        (Nat.card (IndepPartition G m k) : F) * Ring.choose q k := by
  rw [generalizedChromaticPoly_def, Polynomial.map_sum]
  change Polynomial.evalRingHom q _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  change ((Polynomial.C (Nat.card (IndepPartition G m k) : ℚ) * polyChoose k).map
    (Rat.castHom F)).eval q = _
  rw [Polynomial.map_mul, Polynomial.eval_mul, Polynomial.map_C, Polynomial.eval_C,
    eval_map_polyChoose]
  simp [Rat.castHom]

/-- Evaluation of `generalizedChromaticPoly` at `m = 0` is the constant polynomial `1`. -/
@[simp]
theorem generalizedChromaticPoly_zero {I : Type*} (G : SimpleGraph I) :
    generalizedChromaticPoly G 0 = 1 := by
  rw [generalizedChromaticPoly_def]
  have huniq : Unique (IndepPartition G 0 0) :=
    { default :=
        { parts := Fin.elim0
          nonempty := fun r => r.elim0
          isIndep := fun r => r.elim0
          count_eq := fun i => by simp }
      uniq := fun P => by
        ext r
        exact r.elim0 }
  simp [polyChoose]

end Papers.arxiv_2406_02244

end
