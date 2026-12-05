module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Borodulin-Nadzieja, Barnabás Farkas,
   Sebastian Jachimek, Anna Pelczar-Barwacz, "The zoo of combinatorial Banach spaces",
   arXiv:2404.01733, https://arxiv.org/abs/2404.01733, DOI:
   https://doi.org/10.4064/sm240407-14-1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.NormedSpace.BanachProperties
public import PaperLib.Analysis.UnconditionalBasisRigidity.ReflexivityBasis
public import Papers.arxiv_2404_01733.Basic
import Mathlib.Data.Nat.Log
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# The Rapid Farah Family and $\ell_1$-Saturation Without the Schur Property

This module formalizes Section 4.E (`\subsection{The rapid Farah family}`)
of *The zoo of combinatorial Banach spaces* (`arXiv:2404.01733`) under standard Lean axioms:

1. **Dyadic blocks and the rapid Farah family $\mathrm{rFh}$**: on $\mathbb{N}_+ = \{1, 2, \dots\}$,
   the dyadic partition $I_n = [2^{n-1}, 2^n)$ (`dyadicBlock`, `dyadicBlockFinset`), the set of hit
   blocks $D_F = \{n : F \cap I_n \ne \emptyset\}$ (`hitBlocks`), and the finite hereditary cover
   $\mathrm{rFh}$ (`rapidFarahFamily`, `instIsFHCRapidFarahFamily`).
2. **Block seminorms $\|x\|_{n, l}$, norm formula, and Fact $(\star)$**: the seminorms
   `rapidBlockSeminorm`, the strictly-increasing-block norm formula `combENorm_rapidFarahFamily_eq`
   and `norm_rapidFarah_eq_iSup`, and the slow-decay estimate `rapidBlockSeminorm_ge` ($(\star)$).
3. **Failure of $(U_S)$ and of the Schur property**: the normalized dyadic block averages
   $x_n = \chi_{I_n} / |I_n|$ (`rapidAvgVec`), vanishing of $|A \cap I_n| / |I_n|$ for every
   $A \in \overline{\mathrm{rFh}}$, weak nullity of $(x_n)$, and `not_hasSchurProperty_rapidFarah`.
4. **Block-sequence infrastructure (`IsRapidBlockSeq`)**: block-support lower bounds,
   optimal block-subset selection, and concatenated $\mathrm{rFh}$ norm lower bounds used in
   `Papers.arxiv_2404_01733.RapidFarahSaturation`.

## Main declarations

- `Papers.arxiv_2404_01733.dyadicBlock`, `Papers.arxiv_2404_01733.dyadicBlockFinset`,
  `Papers.arxiv_2404_01733.hitBlocks`, `Papers.arxiv_2404_01733.rapidFarahFamily`,
  `Papers.arxiv_2404_01733.instIsFHCRapidFarahFamily`
- `Papers.arxiv_2404_01733.rapidBlockSeminorm`,
  `Papers.arxiv_2404_01733.combENorm_rapidFarahFamily_eq`,
  `Papers.arxiv_2404_01733.norm_rapidFarah_eq_iSup`,
  `Papers.arxiv_2404_01733.rapidBlockSeminorm_ge`
- `Papers.arxiv_2404_01733.rapidAvgVec`,
  `Papers.arxiv_2404_01733.not_hasSchurProperty_rapidFarah`,
  `Papers.arxiv_2404_01733.IsRapidBlockSeq`

## Source correspondence

- `ZOO-fin.tex`, lines 577–610 (`arXiv:2404.01733`).

## Formalization Notes

None (see `Papers.arxiv_2404_01733.RapidFarahSaturation` for the Remark at `ZOO-fin.tex:672`).
-/

public section

noncomputable section

namespace Papers.arxiv_2404_01733

namespace NormedSpace
export PaperLib.NormedSpace.AsymptoticConvexity
  (HasSchurProperty hasSchurProperty_iff_tendsto_zero)
end NormedSpace

open Filter Function Set Topology
open scoped BigOperators ENNReal NNReal lp ZeroAtInfty

/-! ### 1. Dyadic blocks $I_n = [2^{n-1}, 2^n)$ and the rapid Farah family $\mathrm{rFh}$ -/

private def mkPNat (k : ℕ) (hk : 0 < k) : ℕ+ := ⟨k, hk⟩

@[simp]
private theorem coe_mkPNat (k : ℕ) (hk : 0 < k) : ((mkPNat k hk : ℕ+) : ℕ) = k := rfl

/-- The $n$-th dyadic block $I_n = [2^{n-1}, 2^n) \subseteq \mathbb{N}_+$. -/
def dyadicBlock (n : ℕ+) : Set ℕ+ :=
  {k : ℕ+ | 2 ^ ((n : ℕ) - 1) ≤ (k : ℕ) ∧ (k : ℕ) < 2 ^ (n : ℕ)}

theorem dyadicBlock_def (n : ℕ+) :
    dyadicBlock n = {k : ℕ+ | 2 ^ ((n : ℕ) - 1) ≤ (k : ℕ) ∧ (k : ℕ) < 2 ^ (n : ℕ)} := by rfl

@[simp, grind =]
theorem mem_dyadicBlock_iff {n k : ℕ+} :
    k ∈ dyadicBlock n ↔ 2 ^ ((n : ℕ) - 1) ≤ (k : ℕ) ∧ (k : ℕ) < 2 ^ (n : ℕ) := by rfl

/-- Unique dyadic block index $n \in \mathbb{N}_+$ containing $k \in \mathbb{N}_+$, namely
$\lfloor \log_2 k \rfloor + 1$. -/
def dyadicBlockOf (k : ℕ+) : ℕ+ := (Nat.log 2 (k : ℕ)).succPNat

theorem dyadicBlockOf_def (k : ℕ+) : dyadicBlockOf k = (Nat.log 2 (k : ℕ)).succPNat := by rfl

@[simp]
theorem coe_dyadicBlockOf (k : ℕ+) : ((dyadicBlockOf k : ℕ+) : ℕ) = Nat.log 2 (k : ℕ) + 1 := by
  rfl

theorem mem_dyadicBlock_iff_dyadicBlockOf_eq {n k : ℕ+} :
    k ∈ dyadicBlock n ↔ dyadicBlockOf k = n := by
  rw [mem_dyadicBlock_iff, ← PNat.coe_inj, coe_dyadicBlockOf]
  refine ⟨fun ⟨hle, hlt⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hn1 : ((n : ℕ) - 1) + 1 = (n : ℕ) := Nat.sub_add_cancel n.pos
    have hlog : Nat.log 2 (k : ℕ) = (n : ℕ) - 1 := le_antisymm
      (Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by norm_num) k.pos.ne').mpr (hn1 ▸ hlt)))
      ((Nat.le_log_iff_pow_le (by norm_num) k.pos.ne').mpr hle)
    omega
  · rw [show (n : ℕ) - 1 = Nat.log 2 (k : ℕ) by omega, h.symm]
    exact ⟨Nat.pow_log_le_self 2 k.pos.ne', Nat.lt_pow_succ_log_self (by norm_num) (k : ℕ)⟩

theorem mem_dyadicBlock_dyadicBlockOf (k : ℕ+) : k ∈ dyadicBlock (dyadicBlockOf k) :=
  mem_dyadicBlock_iff_dyadicBlockOf_eq.mpr rfl

theorem dyadicBlock_pairwiseDisjoint :
    Pairwise fun m n : ℕ+ ↦ Disjoint (dyadicBlock m) (dyadicBlock n) := fun _ _ hmn ↦
  Set.disjoint_left.mpr fun _ hkm hkn ↦ hmn <|
    (mem_dyadicBlock_iff_dyadicBlockOf_eq.mp hkm).symm.trans
      (mem_dyadicBlock_iff_dyadicBlockOf_eq.mp hkn)

@[simp]
theorem iUnion_dyadicBlock : (⋃ n : ℕ+, dyadicBlock n) = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun k ↦ Set.mem_iUnion.mpr ⟨_, mem_dyadicBlock_dyadicBlockOf k⟩

/-- The $n$-th dyadic block $I_n = [2^{n-1}, 2^n)$ as a `Finset ℕ+`. -/
def dyadicBlockFinset (n : ℕ+) : Finset ℕ+ :=
  (Finset.Ico (2 ^ ((n : ℕ) - 1)) (2 ^ (n : ℕ))).attach.image fun x ↦
    mkPNat x.1 (lt_of_lt_of_le (by positivity) (Finset.mem_Ico.mp x.2).1)

@[simp, grind =]
theorem mem_dyadicBlockFinset_iff {n k : ℕ+} :
    k ∈ dyadicBlockFinset n ↔ 2 ^ ((n : ℕ) - 1) ≤ (k : ℕ) ∧ (k : ℕ) < 2 ^ (n : ℕ) := by
  simp only [dyadicBlockFinset, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  refine ⟨fun ⟨a, ha, hka⟩ ↦ ?_, fun h ↦ ⟨(k : ℕ), Finset.mem_Ico.mpr h, PNat.eq rfl⟩⟩
  have h1 : a = (k : ℕ) := by simpa using congrArg (fun z : ℕ+ ↦ (z : ℕ)) hka
  simpa [h1] using Finset.mem_Ico.mp ha

@[simp]
theorem coe_dyadicBlockFinset (n : ℕ+) : (dyadicBlockFinset n : Set ℕ+) = dyadicBlock n := by
  ext k; simp

@[simp]
theorem card_dyadicBlockFinset (n : ℕ+) : (dyadicBlockFinset n).card = 2 ^ ((n : ℕ) - 1) := by
  let s := Finset.Ico (2 ^ ((n : ℕ) - 1)) (2 ^ (n : ℕ))
  have hinj : Function.Injective (fun x : {a // a ∈ s} ↦
      mkPNat x.1 (lt_of_lt_of_le (by positivity) (Finset.mem_Ico.mp x.2).1)) := fun _ _ hxy ↦
    Subtype.ext (congrArg (fun z : ℕ+ ↦ (z : ℕ)) hxy)
  change (s.attach.image _).card = _
  rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, Nat.card_Ico]
  have hpow : 2 ^ (n : ℕ) = 2 ^ ((n : ℕ) - 1) * 2 := by
    conv_lhs => rw [(Nat.sub_add_cancel n.pos).symm, pow_succ]
  change 2 ^ (n : ℕ) - 2 ^ ((n : ℕ) - 1) = 2 ^ ((n : ℕ) - 1)
  rw [hpow]
  omega

@[simp]
theorem ncard_dyadicBlock (n : ℕ+) : (dyadicBlock n).ncard = 2 ^ ((n : ℕ) - 1) := by
  rw [← coe_dyadicBlockFinset, Set.ncard_coe_finset, card_dyadicBlockFinset]

theorem mem_dyadicBlockFinset_iff_dyadicBlockOf_eq {n k : ℕ+} :
    k ∈ dyadicBlockFinset n ↔ dyadicBlockOf k = n := by
  rw [← Finset.mem_coe, coe_dyadicBlockFinset, mem_dyadicBlock_iff_dyadicBlockOf_eq]

/-- Finite set $D_F = \{n \in \mathbb{N}_+ : F \cap I_n \ne \emptyset\}$ of dyadic blocks hit by a
finite set $F \subseteq \mathbb{N}_+$ (empty if $F$ is infinite). -/
def hitBlocks (F : Set ℕ+) : Finset ℕ+ := by
  classical exact if h : F.Finite then h.toFinset.image dyadicBlockOf else ∅

theorem hitBlocks_of_finite {F : Set ℕ+} (hF : F.Finite) :
    hitBlocks F = hF.toFinset.image dyadicBlockOf := by classical simp [hitBlocks, hF]

@[simp]
theorem hitBlocks_coe_finset (F : Finset ℕ+) :
    hitBlocks (F : Set ℕ+) = F.image dyadicBlockOf := by
  rw [hitBlocks_of_finite F.finite_toSet]; simp

@[simp]
theorem hitBlocks_empty : hitBlocks (∅ : Set ℕ+) = ∅ := by simpa using hitBlocks_coe_finset ∅

theorem mem_hitBlocks_iff {F : Set ℕ+} (hF : F.Finite) {n : ℕ+} :
    n ∈ hitBlocks F ↔ (F ∩ dyadicBlock n).Nonempty := by
  rw [hitBlocks_of_finite hF, Finset.mem_image]
  exact ⟨fun ⟨k, hk, hkn⟩ ↦ ⟨k, hF.mem_toFinset.mp hk,
    mem_dyadicBlock_iff_dyadicBlockOf_eq.mpr hkn⟩,
    fun ⟨k, hkF, hkn⟩ ↦ ⟨k, hF.mem_toFinset.mpr hkF,
      mem_dyadicBlock_iff_dyadicBlockOf_eq.mp hkn⟩⟩

theorem hitBlocks_mono {E F : Set ℕ+} (hEF : E ⊆ F) (hF : F.Finite) :
    hitBlocks E ⊆ hitBlocks F := fun _ hn ↦
  (mem_hitBlocks_iff hF).mpr <|
    ((mem_hitBlocks_iff (hF.subset hEF)).mp hn).mono (Set.inter_subset_inter_left _ hEF)

/-- The **rapid Farah family** (`ZOO-fin.tex:580`):
$\mathrm{rFh} = \{F \in [\mathbb{N}_+]^{<\infty} : |F \cap I_{s_F(n)}| \le 2^{s_F(n)-1} / n
\text{ for all } n \in \mathrm{dom}(s_F)\}$, where $s_F$ is the strictly increasing enumeration of
$D_F = \mathrm{hitBlocks}(F)$. -/
def rapidFarahFamily : Set (Set ℕ+) :=
  {F : Set ℕ+ | F.Finite ∧ ∀ i : Fin (hitBlocks F).card,
    (F ∩ dyadicBlock ((hitBlocks F).orderEmbOfFin rfl i)).ncard ≤
      2 ^ ((((hitBlocks F).orderEmbOfFin rfl i : ℕ+) : ℕ) - 1) / (i.1 + 1)}

theorem rapidFarahFamily_def :
    rapidFarahFamily = {F : Set ℕ+ | F.Finite ∧ ∀ i : Fin (hitBlocks F).card,
      (F ∩ dyadicBlock ((hitBlocks F).orderEmbOfFin rfl i)).ncard ≤
        2 ^ ((((hitBlocks F).orderEmbOfFin rfl i : ℕ+) : ℕ) - 1) / (i.1 + 1)} := by rfl

@[simp, grind =]
theorem mem_rapidFarahFamily_iff {F : Set ℕ+} :
    F ∈ rapidFarahFamily ↔ F.Finite ∧ ∀ i : Fin (hitBlocks F).card,
      (F ∩ dyadicBlock ((hitBlocks F).orderEmbOfFin rfl i)).ncard ≤
        2 ^ ((((hitBlocks F).orderEmbOfFin rfl i : ℕ+) : ℕ) - 1) / (i.1 + 1) := by rfl

private theorem card_fin_filter_lt {n : ℕ} (i : Fin n) :
    (Finset.univ.filter fun j : Fin n ↦ j < i).card = i.1 := by
  rw [← Finset.card_image_of_injective _ Fin.val_injective]
  have heq : (Finset.univ.filter fun j : Fin n ↦ j < i).image Fin.val = Finset.range i.1 := by
    ext a
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨fun ⟨j, hj, hja⟩ ↦ hja ▸ hj, fun ha ↦ ⟨⟨a, ha.trans i.2⟩, ha, rfl⟩⟩
  rw [heq, Finset.card_range]

private theorem orderEmbOfFin_val_eq_card_filter_lt (D : Finset ℕ+) (i : Fin D.card) :
    i.1 = (D.filter (· < D.orderEmbOfFin rfl i)).card := by
  let e := D.orderEmbOfFin rfl
  have heq : D.filter (· < e i) = (Finset.univ.filter fun j : Fin D.card ↦ j < i).image e := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    refine ⟨fun ⟨hxD, hlt⟩ ↦ ?_, fun ⟨j, hji, hjx⟩ ↦ hjx ▸ ⟨Finset.orderEmbOfFin_mem D rfl j,
      e.strictMono hji⟩⟩
    have hmem : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hxD
    rcases hmem with ⟨j, rfl⟩
    exact ⟨j, e.lt_iff_lt.mp hlt, rfl⟩
  rw [heq, Finset.card_image_of_injective _ e.injective, card_fin_filter_lt]

/-- Every dyadic block $I_n$ belongs to $\mathrm{rFh}$. -/
theorem dyadicBlock_mem_rapidFarahFamily (n : ℕ+) : dyadicBlock n ∈ rapidFarahFamily := by
  have hfin : (dyadicBlock n).Finite := by
    rw [← coe_dyadicBlockFinset]; exact (dyadicBlockFinset n).finite_toSet
  have hhit : hitBlocks (dyadicBlock n) = {n} := by
    ext m
    rw [mem_hitBlocks_iff hfin, Finset.mem_singleton]
    refine ⟨fun ⟨k, hkn, hkm⟩ ↦ (mem_dyadicBlock_iff_dyadicBlockOf_eq.mp hkm).symm.trans
      (mem_dyadicBlock_iff_dyadicBlockOf_eq.mp hkn), ?_⟩
    intro hmn; subst m
    refine ⟨mkPNat (2 ^ ((n : ℕ) - 1)) (by positivity), ?_⟩
    rw [Set.inter_self, mem_dyadicBlock_iff, coe_mkPNat]
    have hpow : 2 ^ (n : ℕ) = 2 ^ ((n : ℕ) - 1) * 2 := by
      conv_lhs => rw [(Nat.sub_add_cancel n.pos).symm, pow_succ]
    have hp : 0 < 2 ^ ((n : ℕ) - 1) := by positivity
    exact ⟨le_rfl, by rw [hpow]; omega⟩
  refine mem_rapidFarahFamily_iff.mpr ⟨hfin, fun i ↦ ?_⟩
  have hcard : (hitBlocks (dyadicBlock n)).card = 1 := by rw [hhit, Finset.card_singleton]
  have hi0 : i.1 = 0 := by have hlt := i.2; omega
  have hm : (hitBlocks (dyadicBlock n)).orderEmbOfFin rfl i = n := Finset.mem_singleton.mp
    (hhit ▸ Finset.orderEmbOfFin_mem (hitBlocks (dyadicBlock n)) rfl i)
  rw [hm, Set.inter_self, ncard_dyadicBlock, hi0]; simp

/-- $\mathrm{rFh}$ is a hereditary family of finite sets covering $\mathbb{N}_+$. -/
instance instIsFHCRapidFarahFamily : IsFHC rapidFarahFamily where
  subset_mem E F hEF hF := by
    rcases mem_rapidFarahFamily_iff.mp hF with ⟨hFfin, hFcard⟩
    refine mem_rapidFarahFamily_iff.mpr ⟨hFfin.subset hEF, fun j ↦ ?_⟩
    let m := (hitBlocks E).orderEmbOfFin rfl j
    have hmF : m ∈ Set.range ((hitBlocks F).orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hitBlocks_mono hEF hFfin (Finset.orderEmbOfFin_mem (hitBlocks E) rfl j)
    rcases hmF with ⟨i, hi_eq⟩
    have hji : j.1 ≤ i.1 := by
      rw [orderEmbOfFin_val_eq_card_filter_lt (hitBlocks E) j,
        orderEmbOfFin_val_eq_card_filter_lt (hitBlocks F) i, hi_eq]
      exact Finset.card_le_card (Finset.filter_subset_filter _ (hitBlocks_mono hEF hFfin))
    have hle1 : (E ∩ dyadicBlock m).ncard ≤ (F ∩ dyadicBlock m).ncard :=
      Set.ncard_le_ncard (Set.inter_subset_inter_left _ hEF) (hFfin.inter_of_left _)
    have hle2 : (F ∩ dyadicBlock m).ncard ≤ 2 ^ ((m : ℕ) - 1) / (i.1 + 1) := by
      simpa [m, hi_eq] using hFcard i
    exact hle1.trans (hle2.trans (Nat.div_le_div_left (by omega) (Nat.succ_pos j.1)))
  covers k :=
    ⟨_, dyadicBlock_mem_rapidFarahFamily (dyadicBlockOf k), mem_dyadicBlock_dyadicBlockOf k⟩
  empty_mem := mem_rapidFarahFamily_iff.mpr ⟨Set.finite_empty, fun i ↦
    (Nat.not_lt_zero i.1 (by simpa using i.2)).elim⟩
  finite _ hF := (mem_rapidFarahFamily_iff.mp hF).1

/-! ### 2. Block seminorms $\|x\|_{n, l}$, norm formula, and Fact $(\star)$ -/

/-- Admissible subsets $F \subseteq I_n$ of cardinality at most $\lfloor 2^{n-1} / l \rfloor$. -/
def rapidBlockAdmissible (n : ℕ+) (l : ℕ) : Finset (Finset ℕ+) :=
  (dyadicBlockFinset n).powerset.filter fun F ↦ F.card ≤ 2 ^ ((n : ℕ) - 1) / l

@[simp, grind =]
theorem mem_rapidBlockAdmissible_iff {n : ℕ+} {l : ℕ} {F : Finset ℕ+} :
    F ∈ rapidBlockAdmissible n l ↔ F ⊆ dyadicBlockFinset n ∧ F.card ≤ 2 ^ ((n : ℕ) - 1) / l := by
  simp [rapidBlockAdmissible]

theorem empty_mem_rapidBlockAdmissible (n : ℕ+) (l : ℕ) : ∅ ∈ rapidBlockAdmissible n l := by simp

theorem rapidBlockAdmissible_nonempty (n : ℕ+) (l : ℕ) : (rapidBlockAdmissible n l).Nonempty :=
  ⟨∅, empty_mem_rapidBlockAdmissible n l⟩

/-- The block seminorm (`ZOO-fin.tex:585`):
$\|x\|_{n, l} = \max\{\sum_{i \in F} |x(i)| : F \subseteq I_n \text{ and } |F| \le |I_n| / l\}$. -/
def rapidBlockSeminorm (n : ℕ+) (l : ℕ) (x : ℕ+ → ℝ) : ℝ :=
  (rapidBlockAdmissible n l).sup' (rapidBlockAdmissible_nonempty n l) fun F ↦ ∑ i ∈ F, |x i|

theorem rapidBlockSeminorm_def (n : ℕ+) (l : ℕ) (x : ℕ+ → ℝ) :
    rapidBlockSeminorm n l x =
      (rapidBlockAdmissible n l).sup' (rapidBlockAdmissible_nonempty n l)
        fun F ↦ ∑ i ∈ F, |x i| := by rfl

theorem sum_le_rapidBlockSeminorm {n : ℕ+} {l : ℕ} {F : Finset ℕ+}
    (hF : F ∈ rapidBlockAdmissible n l) (x : ℕ+ → ℝ) :
    ∑ i ∈ F, |x i| ≤ rapidBlockSeminorm n l x := by
  rw [rapidBlockSeminorm_def]; exact Finset.le_sup' (f := fun G : Finset ℕ+ ↦ ∑ i ∈ G, |x i|) hF

theorem rapidBlockSeminorm_nonneg (n : ℕ+) (l : ℕ) (x : ℕ+ → ℝ) :
    0 ≤ rapidBlockSeminorm n l x := by
  simpa using sum_le_rapidBlockSeminorm (empty_mem_rapidBlockAdmissible n l) x

theorem exists_mem_rapidBlockAdmissible_eq (n : ℕ+) (l : ℕ) (x : ℕ+ → ℝ) :
    ∃ F ∈ rapidBlockAdmissible n l, rapidBlockSeminorm n l x = ∑ i ∈ F, |x i| := by
  rw [rapidBlockSeminorm_def]
  exact Finset.exists_mem_eq_sup' (rapidBlockAdmissible_nonempty n l)
    (fun G : Finset ℕ+ ↦ ∑ i ∈ G, |x i|)

@[simp]
theorem rapidBlockSeminorm_zero (n : ℕ+) (l : ℕ) : rapidBlockSeminorm n l 0 = 0 :=
  le_antisymm (by rw [rapidBlockSeminorm_def]; exact Finset.sup'_le _ _ fun _ _ ↦ by simp)
    (rapidBlockSeminorm_nonneg n l 0)

theorem rapidBlockSeminorm_smul (n : ℕ+) (l : ℕ) (c : ℝ) (x : ℕ+ → ℝ) :
    rapidBlockSeminorm n l (c • x) = |c| * rapidBlockSeminorm n l x := by
  refine le_antisymm ?_ ?_
  · rw [rapidBlockSeminorm_def]
    refine Finset.sup'_le _ _ fun F hF ↦ ?_
    rw [show ∑ i ∈ F, |(c • x) i| = |c| * ∑ i ∈ F, |x i| by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ abs_mul c (x i)]
    exact mul_le_mul_of_nonneg_left (sum_le_rapidBlockSeminorm hF x) (abs_nonneg c)
  · obtain ⟨F, hF, hFeq⟩ := exists_mem_rapidBlockAdmissible_eq n l x
    rw [hFeq, Finset.mul_sum, show ∑ i ∈ F, |c| * |x i| = ∑ i ∈ F, |(c • x) i| from
      Finset.sum_congr rfl fun i _ ↦ (abs_mul c (x i)).symm]
    exact sum_le_rapidBlockSeminorm hF (c • x)

theorem rapidBlockSeminorm_add_le (n : ℕ+) (l : ℕ) (x y : ℕ+ → ℝ) :
    rapidBlockSeminorm n l (x + y) ≤ rapidBlockSeminorm n l x + rapidBlockSeminorm n l y := by
  rw [rapidBlockSeminorm_def]
  refine Finset.sup'_le _ _ fun F hF ↦ ?_
  exact (Finset.sum_le_sum fun i _ ↦ abs_add_le (x i) (y i)).trans
    (Finset.sum_add_distrib.trans_le
      (add_le_add (sum_le_rapidBlockSeminorm hF x) (sum_le_rapidBlockSeminorm hF y)))

theorem rapidBlockSeminorm_anti_left (n : ℕ+) {l₁ l₂ : ℕ} (hl₁ : 1 ≤ l₁) (hle : l₁ ≤ l₂)
    (x : ℕ+ → ℝ) : rapidBlockSeminorm n l₂ x ≤ rapidBlockSeminorm n l₁ x := by
  rw [rapidBlockSeminorm_def]
  refine Finset.sup'_le _ _ fun F hF ↦ sum_le_rapidBlockSeminorm ?_ x
  rcases mem_rapidBlockAdmissible_iff.mp hF with ⟨hsub, hcard⟩
  exact mem_rapidBlockAdmissible_iff.mpr ⟨hsub, hcard.trans (Nat.div_le_div_left hle hl₁)⟩

theorem rapidBlockSeminorm_congr {n : ℕ+} {l : ℕ} {x y : ℕ+ → ℝ}
    (h : ∀ k ∈ dyadicBlockFinset n, x k = y k) :
    rapidBlockSeminorm n l x = rapidBlockSeminorm n l y := by
  have hle {a b : ℕ+ → ℝ} (hab : ∀ k ∈ dyadicBlockFinset n, a k = b k) :
      rapidBlockSeminorm n l a ≤ rapidBlockSeminorm n l b := by
    rw [rapidBlockSeminorm_def]
    refine Finset.sup'_le _ _ fun F hF ↦ ?_
    rw [Finset.sum_congr rfl fun k hk ↦ by rw [hab k ((mem_rapidBlockAdmissible_iff.mp hF).1 hk)]]
    exact sum_le_rapidBlockSeminorm hF b
  exact le_antisymm (hle h) (hle fun k hk ↦ (h k hk).symm)

theorem rapidBlockSeminorm_eq_zero_of_eq_zero {n : ℕ+} {l : ℕ} {x : ℕ+ → ℝ}
    (h : ∀ k ∈ dyadicBlockFinset n, x k = 0) :
    rapidBlockSeminorm n l x = 0 := by
  rw [rapidBlockSeminorm_congr (y := 0) h, rapidBlockSeminorm_zero]

theorem rapidBlockSeminorm_le_norm (n : ℕ+) (l : ℕ) (x : CombSpace rapidFarahFamily) :
    rapidBlockSeminorm n l x ≤ ‖x‖ := by
  obtain ⟨F, hF, hFeq⟩ := exists_mem_rapidBlockAdmissible_eq n l x
  have hFsub : (F : Set ℕ+) ⊆ dyadicBlock n := by
    rw [← coe_dyadicBlockFinset]
    exact Finset.coe_subset.mpr (mem_rapidBlockAdmissible_iff.mp hF).1
  have hFmem : (F : Set ℕ+) ∈ rapidFarahFamily :=
    IsHereditary.subset_mem hFsub (dyadicBlock_mem_rapidFarahFamily n)
  have hle : ENNReal.ofReal (∑ i ∈ F, |x i|) ≤ combENorm rapidFarahFamily x := by
    rw [combENorm_eq_iSup_of_forall_finite (fun _ hG ↦ IsFHC.finite hG)]
    exact le_iSup₂_of_le F hFmem le_rfl
  rw [← CombSpace.ofReal_norm rapidFarahFamily x,
    ENNReal.ofReal_le_ofReal_iff (norm_nonneg x)] at hle
  linarith

theorem strictMono_pnat_ge {nseq : ℕ → ℕ+} (hn : StrictMono nseq) :
    ∀ k : ℕ, k + 1 ≤ (nseq k : ℕ)
  | 0 => (nseq 0).pos
  | k + 1 => by
    have hlt : (nseq k : ℕ) < (nseq (k + 1) : ℕ) := hn (Nat.lt_succ_self k)
    have ih := strictMono_pnat_ge hn k
    omega

private def extendFinsetOrderEmb (D : Finset ℕ+) (k : ℕ) : ℕ+ :=
  if hk : k < D.card then D.orderEmbOfFin rfl ⟨k, hk⟩
  else mkPNat ((D.sup fun b : ℕ+ ↦ (b : ℕ)) + k + 1) (by positivity)

private theorem strictMono_extendFinsetOrderEmb (D : Finset ℕ+) :
    StrictMono (extendFinsetOrderEmb D) := fun a b hab ↦ by
  change (extendFinsetOrderEmb D a : ℕ) < (extendFinsetOrderEmb D b : ℕ)
  by_cases ha : a < D.card <;> by_cases hb : b < D.card
  · simp only [extendFinsetOrderEmb, ha, hb, ↓reduceDIte]
    exact (D.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr hab)
  · simp only [extendFinsetOrderEmb, ha, hb, ↓reduceDIte, coe_mkPNat]
    have hle : (D.orderEmbOfFin rfl ⟨a, ha⟩ : ℕ) ≤ D.sup fun c : ℕ+ ↦ (c : ℕ) :=
      Finset.le_sup (f := fun c : ℕ+ ↦ (c : ℕ)) (Finset.orderEmbOfFin_mem D rfl ⟨a, ha⟩)
    omega
  · omega
  · simp only [extendFinsetOrderEmb, ha, hb, ↓reduceDIte, coe_mkPNat]; omega

private theorem sum_abs_le_sum_hitBlocks {F : Finset ℕ+} (hF : (F : Set ℕ+) ∈ rapidFarahFamily)
    (x : ℕ+ → ℝ) :
    ∑ u ∈ F, |x u| ≤
      ∑ i : Fin (hitBlocks (F : Set ℕ+)).card,
        rapidBlockSeminorm ((hitBlocks (F : Set ℕ+)).orderEmbOfFin rfl i) (i.1 + 1) x := by
  classical
  let D := hitBlocks (F : Set ℕ+)
  have hsplit : ∑ u ∈ F, |x u| = ∑ m ∈ D, ∑ u ∈ F.filter (· ∈ dyadicBlockFinset m), |x u| := by
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_subset (fun u hu ↦ Finset.mem_biUnion.mpr ⟨dyadicBlockOf u, ?_,
        Finset.mem_filter.mpr ⟨hu, mem_dyadicBlockFinset_iff_dyadicBlockOf_eq.mpr rfl⟩⟩)
        fun u hun hu0 ↦ ?_
      · rw [show D = F.image dyadicBlockOf from hitBlocks_coe_finset F]
        exact Finset.mem_image_of_mem _ hu
      · rcases Finset.mem_biUnion.mp hun with ⟨_, _, hum⟩
        exact absurd (Finset.mem_filter.mp hum).1 hu0
    · intro m₁ _ m₂ _ hne
      refine Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ hne <|
        (mem_dyadicBlockFinset_iff_dyadicBlockOf_eq.mp (Finset.mem_filter.mp hu₁).2).symm.trans
          (mem_dyadicBlockFinset_iff_dyadicBlockOf_eq.mp (Finset.mem_filter.mp hu₂).2)
  have hreord : (∑ m ∈ D, ∑ u ∈ F.filter (· ∈ dyadicBlockFinset m), |x u|) =
      ∑ i : Fin D.card, ∑ u ∈ F.filter (· ∈ dyadicBlockFinset (D.orderEmbOfFin rfl i)), |x u| := by
    refine (Finset.sum_nbij (fun i : Fin D.card ↦ D.orderEmbOfFin rfl i)
      (fun i _ ↦ Finset.orderEmbOfFin_mem D rfl i)
      (fun _ _ _ _ h ↦ (D.orderEmbOfFin rfl).injective h) (fun m hm ↦ ?_) (fun _ _ ↦ rfl)).symm
    have hmem : m ∈ Set.range (D.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hm
    rcases hmem with ⟨i, rfl⟩
    exact ⟨i, Finset.mem_univ i, rfl⟩
  rw [hsplit, hreord]
  refine Finset.sum_le_sum fun i _ ↦ sum_le_rapidBlockSeminorm
    (mem_rapidBlockAdmissible_iff.mpr ⟨fun u hu ↦ (Finset.mem_filter.mp hu).2, ?_⟩) x
  have heq_set : ((F.filter (· ∈ dyadicBlockFinset (D.orderEmbOfFin rfl i)) :
      Finset ℕ+) : Set ℕ+) = (F : Set ℕ+) ∩ dyadicBlock (D.orderEmbOfFin rfl i) := by ext u; simp
  rw [← Set.ncard_coe_finset, heq_set]
  exact (mem_rapidFarahFamily_iff.mp hF).2 i

private theorem biUnion_mem_rapidFarahFamily {M : ℕ} {m : ℕ → ℕ+}
    (hm : ∀ a b, a < b → b < M → m a < m b) {F : ℕ → Finset ℕ+}
    (hF : ∀ k < M, F k ∈ rapidBlockAdmissible (m k) (k + 1)) :
    (((Finset.range M).biUnion F : Finset ℕ+) : Set ℕ+) ∈ rapidFarahFamily := by
  set G : Finset ℕ+ := (Finset.range M).biUnion F
  have hGsub : hitBlocks (G : Set ℕ+) ⊆ (Finset.range M).image m := by
    rw [hitBlocks_coe_finset]
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨u, huG, rfl⟩
    rcases Finset.mem_biUnion.mp huG with ⟨k, hkM, huFk⟩
    have hu_b := (mem_rapidBlockAdmissible_iff.mp (hF k (Finset.mem_range.mp hkM))).1 huFk
    exact Finset.mem_image.mpr ⟨k, hkM, (mem_dyadicBlockFinset_iff_dyadicBlockOf_eq.mp hu_b).symm⟩
  refine mem_rapidFarahFamily_iff.mpr ⟨G.finite_toSet, fun i ↦ ?_⟩
  set b := (hitBlocks (G : Set ℕ+)).orderEmbOfFin rfl i
  rcases Finset.mem_image.mp (hGsub (Finset.orderEmbOfFin_mem _ rfl i)) with ⟨k, hkM_mem, hmk⟩
  have hkM : k < M := Finset.mem_range.mp hkM_mem
  have hik : i.1 ≤ k := by
    rw [orderEmbOfFin_val_eq_card_filter_lt (hitBlocks (G : Set ℕ+)) i]
    have hflt : (hitBlocks (G : Set ℕ+)).filter (· < b) ⊆ (Finset.range k).image m := fun c hc ↦ by
      rcases Finset.mem_filter.mp hc with ⟨hc_hit, hcb⟩
      rcases Finset.mem_image.mp (hGsub hc_hit) with ⟨k', hk'M, rfl⟩
      refine Finset.mem_image.mpr ⟨k', Finset.mem_range.mpr ?_, rfl⟩
      by_contra hge
      rcases eq_or_lt_of_le (le_of_not_gt hge) with rfl | hlt
      · exact lt_irrefl _ (hmk ▸ hcb)
      · exact not_lt_of_ge (hm k k' hlt (Finset.mem_range.mp hk'M)).le (hmk ▸ hcb)
    exact (Finset.card_le_card hflt).trans (Finset.card_image_le.trans (by simp))
  have hinter : ((G : Set ℕ+) ∩ dyadicBlock b) ⊆ (F k : Set ℕ+) := fun u ⟨huG, hub⟩ ↦ by
    rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp huG) with ⟨k', hk'M_mem, huFk'⟩
    have hk'M : k' < M := Finset.mem_range.mp hk'M_mem
    have hu_b' := (mem_rapidBlockAdmissible_iff.mp (hF k' hk'M)).1 huFk'
    have hmk_eq : m k' = m k := (mem_dyadicBlockFinset_iff_dyadicBlockOf_eq.mp hu_b').symm.trans
      ((mem_dyadicBlock_iff_dyadicBlockOf_eq.mp hub).trans hmk.symm)
    rcases lt_trichotomy k' k with hlt | rfl | hgt
    · exact absurd hmk_eq (hm k' k hlt hkM).ne
    · exact huFk'
    · exact absurd hmk_eq.symm (hm k k' hgt hk'M).ne
  have hncard : ((G : Set ℕ+) ∩ dyadicBlock b).ncard ≤ (F k).card := by
    simpa [Set.ncard_coe_finset] using Set.ncard_le_ncard hinter (F k).finite_toSet
  have hFk_card := hmk ▸ (mem_rapidBlockAdmissible_iff.mp (hF k hkM)).2
  exact hncard.trans (hFk_card.trans (Nat.div_le_div_left (by omega) (Nat.succ_pos i.1)))

/-- Extended norm formula (`ZOO-fin.tex:587`): for any $x \in \mathbb{R}^{\mathbb{N}_+}$,
$\|x\|_{\mathrm{rFh}} =
\sup\{\sum_{k=1}^\infty \|x\|_{n_k, k} : (n_k) \text{ strictly increasing}\}$. -/
theorem combENorm_rapidFarahFamily_eq (x : ℕ+ → ℝ) :
    combENorm rapidFarahFamily x =
      ⨆ (nseq : ℕ → ℕ+) (_ : StrictMono nseq),
        ∑' k : ℕ, ENNReal.ofReal (rapidBlockSeminorm (nseq k) (k + 1) x) := by
  rw [combENorm_eq_iSup_of_forall_finite (fun _ hF ↦ IsFHC.finite hF)]
  refine le_antisymm (iSup₂_le fun F hF ↦ ?_) (iSup₂_le fun nseq hnseq ↦ ?_)
  · let D := hitBlocks (F : Set ℕ+)
    let nseq := extendFinsetOrderEmb D
    refine le_iSup₂_of_le nseq (strictMono_extendFinsetOrderEmb D) ?_
    have hpart : ∑ u ∈ F, |x u| ≤
        ∑ k ∈ Finset.range D.card, rapidBlockSeminorm (nseq k) (k + 1) x := by
      refine (sum_abs_le_sum_hitBlocks hF x).trans_eq ?_
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [nseq, extendFinsetOrderEmb]
      split_ifs with hk <;> [rfl; exact absurd i.2 hk]
    calc ENNReal.ofReal (∑ u ∈ F, |x u|)
        ≤ ENNReal.ofReal (∑ k ∈ Finset.range D.card, rapidBlockSeminorm (nseq k) (k + 1) x) :=
          ENNReal.ofReal_le_ofReal hpart
      _ = ∑ k ∈ Finset.range D.card, ENNReal.ofReal (rapidBlockSeminorm (nseq k) (k + 1) x) :=
          ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ rapidBlockSeminorm_nonneg _ _ _
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (rapidBlockSeminorm (nseq k) (k + 1) x) :=
          sum_le_tsum (Finset.range D.card)
  · rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun M ↦ ?_
    choose Fk hFk hFk_eq using fun k ↦ exists_mem_rapidBlockAdmissible_eq (nseq k) (k + 1) x
    let G : Finset ℕ+ := (Finset.range M).biUnion Fk
    have hG_mem : (G : Set ℕ+) ∈ rapidFarahFamily :=
      biUnion_mem_rapidFarahFamily (fun a b hab _ ↦ hnseq hab) (fun k _ ↦ hFk k)
    have hdisj : Set.PairwiseDisjoint (Finset.range M : Set ℕ) Fk := fun a _ b _ hab ↦
      Finset.disjoint_left.mpr fun u hua hub ↦ hab <| hnseq.injective <|
        (mem_dyadicBlockFinset_iff_dyadicBlockOf_eq.mp
          ((mem_rapidBlockAdmissible_iff.mp (hFk a)).1 hua)).symm.trans
        (mem_dyadicBlockFinset_iff_dyadicBlockOf_eq.mp
          ((mem_rapidBlockAdmissible_iff.mp (hFk b)).1 hub))
    have hsum : ∑ k ∈ Finset.range M, ENNReal.ofReal (rapidBlockSeminorm (nseq k) (k + 1) x) =
        ENNReal.ofReal (∑ u ∈ G, |x u|) := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ rapidBlockSeminorm_nonneg _ _ _]
      congr 1
      rw [Finset.sum_biUnion hdisj]
      exact Finset.sum_congr rfl fun k _ ↦ hFk_eq k
    rw [hsum]
    exact le_iSup₂_of_le G hG_mem le_rfl

theorem summable_rapidBlockSeminorm_of_strictMono (x : CombSpace rapidFarahFamily)
    {nseq : ℕ → ℕ+} (hnseq : StrictMono nseq) :
    Summable fun k : ℕ ↦ rapidBlockSeminorm (nseq k) (k + 1) x := by
  refine summable_of_sum_range_le (c := ‖x‖) (fun _ ↦ rapidBlockSeminorm_nonneg _ _ _) fun M ↦ ?_
  have hle : ∑ k ∈ Finset.range M, ENNReal.ofReal (rapidBlockSeminorm (nseq k) (k + 1) x) ≤
      combENorm rapidFarahFamily x := by
    rw [combENorm_rapidFarahFamily_eq]
    exact (sum_le_tsum (Finset.range M)).trans
      (le_iSup₂ (f := fun (s : ℕ → ℕ+) _ ↦
        ∑' k : ℕ, ENNReal.ofReal (rapidBlockSeminorm (s k) (k + 1) x)) nseq hnseq)
  rwa [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ rapidBlockSeminorm_nonneg _ _ _),
    ← CombSpace.ofReal_norm rapidFarahFamily x,
    ENNReal.ofReal_le_ofReal_iff (norm_nonneg x)] at hle

/-- Real-valued norm formula (`ZOO-fin.tex:587`) on $X_{\mathrm{rFh}}$. -/
theorem norm_rapidFarah_eq_iSup (x : CombSpace rapidFarahFamily) :
    ‖x‖ = ⨆ (nseq : ℕ → ℕ+) (_ : StrictMono nseq),
      ∑' k : ℕ, rapidBlockSeminorm (nseq k) (k + 1) x := by
  have hinner_le (nseq : ℕ → ℕ+) :
      (⨆ (_ : StrictMono nseq), ∑' k : ℕ, rapidBlockSeminorm (nseq k) (k + 1) x) ≤ ‖x‖ := by
    by_cases hn : StrictMono nseq
    · have : Nonempty (StrictMono nseq) := ⟨hn⟩
      refine ciSup_le fun _ ↦ ?_
      have hsum := summable_rapidBlockSeminorm_of_strictMono x hn
      have hle : ∑' k : ℕ, ENNReal.ofReal (rapidBlockSeminorm (nseq k) (k + 1) x) ≤
          combENorm rapidFarahFamily x := by
        rw [combENorm_rapidFarahFamily_eq]
        exact le_iSup₂ (f := fun (s : ℕ → ℕ+) _ ↦
          ∑' k : ℕ, ENNReal.ofReal (rapidBlockSeminorm (s k) (k + 1) x)) nseq hn
      rwa [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ rapidBlockSeminorm_nonneg _ _ _) hsum,
        ← CombSpace.ofReal_norm rapidFarahFamily x,
        ENNReal.ofReal_le_ofReal_iff (norm_nonneg x)] at hle
    · have : IsEmpty (StrictMono nseq) := ⟨hn⟩
      rw [Real.iSup_of_isEmpty]; exact norm_nonneg x
  refine le_antisymm ?_ (ciSup_le hinner_le)
  let rhs := ⨆ (nseq : ℕ → ℕ+) (_ : StrictMono nseq),
    ∑' k : ℕ, rapidBlockSeminorm (nseq k) (k + 1) x
  have hle_rhs {nseq : ℕ → ℕ+} (hn : StrictMono nseq) :
      (∑' k : ℕ, rapidBlockSeminorm (nseq k) (k + 1) x) ≤ rhs :=
    (le_ciSup ⟨_, Set.forall_mem_range.mpr fun _ ↦ le_rfl⟩ hn).trans
      (le_ciSup ⟨‖x‖, Set.forall_mem_range.mpr hinner_le⟩ nseq)
  have hrhs_nn : 0 ≤ rhs := (tsum_nonneg fun _ ↦ rapidBlockSeminorm_nonneg _ _ _).trans
    (hle_rhs (strictMono_extendFinsetOrderEmb ∅))
  rw [CombSpace.norm_le_iff hrhs_nn, combENorm_rapidFarahFamily_eq]
  refine iSup₂_le fun nseq hnseq ↦ ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ rapidBlockSeminorm_nonneg _ _ _)
    (summable_rapidBlockSeminorm_of_strictMono x hnseq)]
  exact ENNReal.ofReal_le_ofReal (hle_rhs hnseq)

private theorem exists_subset_card_mul_sum_ge :
    ∀ (m : ℕ) (F : Finset ℕ+) (_ : F.card = m) (K' : ℕ) (_ : K' ≤ m) (f : ℕ+ → ℝ)
      (_ : ∀ i ∈ F, 0 ≤ f i),
      ∃ G ⊆ F, G.card = K' ∧ (K' : ℝ) * ∑ i ∈ F, f i ≤ (m : ℝ) * ∑ i ∈ G, f i
  | 0, F, _, K', hK', _, _ => by
    have hK0 : K' = 0 := by omega
    subst hK0; exact ⟨∅, Finset.empty_subset F, rfl, by simp⟩
  | k + 1, F, hF, K', hK', f, hf => by
    rcases eq_or_lt_of_le hK' with rfl | hlt
    · exact ⟨F, Subset.rfl, hF, le_rfl⟩
    · have hK'k : K' ≤ k := Nat.lt_succ_iff.mp hlt
      obtain ⟨u, huF, humin⟩ := F.exists_min_image f (Finset.card_pos.mp (by omega))
      let F' := F.erase u
      have hF'card : F'.card = k := by rw [Finset.card_erase_of_mem huF, hF]; rfl
      have hsum_split : ∑ i ∈ F', f i + f u = ∑ i ∈ F, f i := Finset.sum_erase_add F f huF
      have hmin_le : ((k : ℝ) + 1) * f u ≤ ∑ i ∈ F, f i :=
        (by simp [hF] : ((k : ℝ) + 1) * f u = ∑ _i ∈ F, f u).trans_le
          (Finset.sum_le_sum fun i hi ↦ humin i hi)
      have hstep : (k : ℝ) * ∑ i ∈ F, f i ≤ ((k : ℝ) + 1) * ∑ i ∈ F', f i := by
        have hid : ((k : ℝ) + 1) * ∑ i ∈ F', f i + ((k : ℝ) + 1) * f u =
            (k : ℝ) * ∑ i ∈ F, f i + ∑ i ∈ F, f i := by rw [← hsum_split]; ring
        linarith
      obtain ⟨G, hGF', hGcard, hGsum⟩ := exists_subset_card_mul_sum_ge k F' hF'card K' hK'k f
        fun i hi ↦ hf i (Finset.mem_of_mem_erase hi)
      refine ⟨G, hGF'.trans (Finset.erase_subset u F), hGcard, ?_⟩
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · have hK0 : K' = 0 := by omega
        subst hK0; rw [Finset.card_eq_zero.mp hGcard]; simp
      · have hk_real : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
        rw [show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; rfl]
        refine le_of_mul_le_mul_left ?_ hk_real
        calc (k : ℝ) * ((K' : ℝ) * ∑ i ∈ F, f i)
            = (K' : ℝ) * ((k : ℝ) * ∑ i ∈ F, f i) := by ring
          _ ≤ (K' : ℝ) * (((k : ℝ) + 1) * ∑ i ∈ F', f i) :=
              mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg K')
          _ = ((k : ℝ) + 1) * ((K' : ℝ) * ∑ i ∈ F', f i) := by ring
          _ ≤ ((k : ℝ) + 1) * ((k : ℝ) * ∑ i ∈ G, f i) :=
              mul_le_mul_of_nonneg_left hGsum (by positivity)
          _ = (k : ℝ) * (((k : ℝ) + 1) * ∑ i ∈ G, f i) := by ring

/-- **Fact $(\star)$** (`ZOO-fin.tex:590–600`): if $1 \le l \le l'$ and $(l' + 1)^2 \le 2^{n-1}$,
then $\|x\|_{n, l'} \ge \frac{l}{l' + 1} \|x\|_{n, l}$. -/
theorem rapidBlockSeminorm_ge (n : ℕ+) {l l' : ℕ} (hl : 1 ≤ l) (hll' : l ≤ l')
    (hpow : (l' + 1) ^ 2 ≤ 2 ^ ((n : ℕ) - 1)) (x : ℕ+ → ℝ) :
    ((l : ℝ) / ((l' : ℝ) + 1)) * rapidBlockSeminorm n l x ≤ rapidBlockSeminorm n l' x := by
  let M := 2 ^ ((n : ℕ) - 1)
  obtain ⟨F, hF, hFeq⟩ := exists_mem_rapidBlockAdmissible_eq n l x
  rcases mem_rapidBlockAdmissible_iff.mp hF with ⟨hFsub, hFcard⟩
  let K := F.card
  let K' := M / l'
  have hl'_pos : 0 < (l' : ℝ) + 1 := by positivity
  by_cases hKK' : K ≤ K'
  · have hle1 : (l : ℝ) / ((l' : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hl'_pos]; exact_mod_cast hll'.trans (Nat.le_succ l')
    calc ((l : ℝ) / ((l' : ℝ) + 1)) * rapidBlockSeminorm n l x
        ≤ 1 * rapidBlockSeminorm n l x :=
          mul_le_mul_of_nonneg_right hle1 (rapidBlockSeminorm_nonneg n l x)
      _ = ∑ i ∈ F, |x i| := by rw [one_mul, hFeq]
      _ ≤ rapidBlockSeminorm n l' x :=
          sum_le_rapidBlockSeminorm (mem_rapidBlockAdmissible_iff.mpr ⟨hFsub, hKK'⟩) x
  · obtain ⟨G, hGF, hGcard, hGsum⟩ := exists_subset_card_mul_sum_ge K F rfl K'
      (le_of_not_ge hKK') (fun i ↦ |x i|) (fun _ _ ↦ abs_nonneg _)
    have hGadm : G ∈ rapidBlockAdmissible n l' :=
      mem_rapidBlockAdmissible_iff.mpr ⟨hGF.trans hFsub, hGcard.le⟩
    have hdiv_nat : l * (M / l) ≤ (l' + 1) * K' := by
      have hl'1 : 1 ≤ l' := hl.trans hll'
      have hZ : (l' : ℤ) * ((l : ℤ) * ((M / l : ℕ) : ℤ)) ≤
          (l' : ℤ) * (((l' : ℤ) + 1) * (K' : ℤ)) := by
        have h1 : (l' : ℤ) * (K' : ℤ) + ((M % l' : ℕ) : ℤ) = (M : ℤ) := by
          exact_mod_cast Nat.div_add_mod M l'
        have h2 : ((M % l' : ℕ) : ℤ) ≤ (l' : ℤ) - 1 := by
          have := Nat.mod_lt M hl'1; omega
        have h3 : (l : ℤ) * ((M / l : ℕ) : ℤ) ≤ (M : ℤ) := by exact_mod_cast Nat.mul_div_le M l
        have h4 : ((l' : ℤ) + 1) ^ 2 ≤ (M : ℤ) := by exact_mod_cast hpow
        have h5 : (1 : ℤ) ≤ (l' : ℤ) := by exact_mod_cast hl'1
        nlinarith
      have hZ' : ((l * (M / l) : ℕ) : ℤ) ≤ (((l' + 1) * K' : ℕ) : ℤ) := by
        push_cast
        exact le_of_mul_le_mul_left hZ (by exact_mod_cast hl'1 : (0 : ℤ) < (l' : ℤ))
      exact Int.ofNat_le.mp hZ'
    have hKL_real : (l : ℝ) * (K : ℝ) ≤ ((l' : ℝ) + 1) * (K' : ℝ) := by
      exact_mod_cast (Nat.mul_le_mul_left l hFcard).trans hdiv_nat
    rw [div_mul_eq_mul_div, div_le_iff₀ hl'_pos, hFeq]
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    refine le_of_mul_le_mul_left ?_ hK_pos
    calc (K : ℝ) * ((l : ℝ) * ∑ i ∈ F, |x i|)
        = ((l : ℝ) * (K : ℝ)) * ∑ i ∈ F, |x i| := by ring
      _ ≤ (((l' : ℝ) + 1) * (K' : ℝ)) * ∑ i ∈ F, |x i| :=
          mul_le_mul_of_nonneg_right hKL_real (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      _ = ((l' : ℝ) + 1) * ((K' : ℝ) * ∑ i ∈ F, |x i|) := by ring
      _ ≤ ((l' : ℝ) + 1) * ((K : ℝ) * ∑ i ∈ G, |x i|) :=
          mul_le_mul_of_nonneg_left hGsum hl'_pos.le
      _ ≤ ((l' : ℝ) + 1) * ((K : ℝ) * rapidBlockSeminorm n l' x) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (sum_le_rapidBlockSeminorm hGadm x) hK_pos.le) hl'_pos.le
      _ = (K : ℝ) * (rapidBlockSeminorm n l' x * ((l' : ℝ) + 1)) := by ring

/-! ### 3. Block averages $x_n = \chi_{I_n} / |I_n|$, failure of $(U_S)$, and non-Schur -/

/-- Normalized dyadic block average $x_n = \chi_{I_n} / |I_n| \in X_{\mathrm{rFh}}$
(`ZOO-fin.tex:581, 671`). -/
def rapidAvgVec (n : ℕ+) : CombSpace rapidFarahFamily :=
  (2 ^ ((n : ℕ) - 1) : ℝ)⁻¹ • ∑ k ∈ dyadicBlockFinset n, CombSpace.basisVec rapidFarahFamily k

theorem rapidAvgVec_def (n : ℕ+) :
    rapidAvgVec n = (2 ^ ((n : ℕ) - 1) : ℝ)⁻¹ •
      ∑ k ∈ dyadicBlockFinset n, CombSpace.basisVec rapidFarahFamily k := by rfl

@[simp, grind =]
theorem rapidAvgVec_apply_of_mem {n k : ℕ+} (hk : k ∈ dyadicBlock n) :
    rapidAvgVec n k = (2 ^ ((n : ℕ) - 1) : ℝ)⁻¹ := by
  have hk' : k ∈ dyadicBlockFinset n := by simpa using hk
  rw [rapidAvgVec_def, CombSpace.smul_apply, CombSpace.sum_apply, Finset.sum_eq_single k]
  · simp
  · intro j _ hjk; simp [CombSpace.basisVec_apply_of_ne rapidFarahFamily hjk.symm]
  · intro hnot; exact absurd hk' hnot

@[simp, grind =]
theorem rapidAvgVec_apply_of_notMem {n k : ℕ+} (hk : k ∉ dyadicBlock n) :
    rapidAvgVec n k = 0 := by
  have hk' : k ∉ dyadicBlockFinset n := by simpa using hk
  rw [rapidAvgVec_def, CombSpace.smul_apply, CombSpace.sum_apply, Finset.sum_eq_zero]
  · ring
  · intro j hj
    exact by simp [CombSpace.basisVec_apply_of_ne rapidFarahFamily (fun h : k = j ↦ hk' (h ▸ hj))]

theorem rapidBlockSeminorm_rapidAvgVec_same (n : ℕ+) (l : ℕ) :
    rapidBlockSeminorm n l (rapidAvgVec n) =
      ((2 ^ ((n : ℕ) - 1) / l : ℕ) : ℝ) / (2 ^ ((n : ℕ) - 1) : ℝ) := by
  have hpos : (0 : ℝ) < (2 ^ ((n : ℕ) - 1) : ℝ) := by positivity
  have hsum_eq {F : Finset ℕ+} (hFsub : F ⊆ dyadicBlockFinset n) :
      ∑ i ∈ F, |rapidAvgVec n i| = (F.card : ℝ) / (2 ^ ((n : ℕ) - 1) : ℝ) := by
    have hval : ∀ i ∈ F, |rapidAvgVec n i| = (2 ^ ((n : ℕ) - 1) : ℝ)⁻¹ := fun i hi ↦ by
      rw [rapidAvgVec_apply_of_mem (by simpa using hFsub hi), abs_of_pos (inv_pos.mpr hpos)]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  refine le_antisymm ?_ ?_
  · rw [rapidBlockSeminorm_def]
    refine Finset.sup'_le _ _ fun F hF ↦ ?_
    rcases mem_rapidBlockAdmissible_iff.mp hF with ⟨hFsub, hFcard⟩
    rw [hsum_eq hFsub]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hFcard) hpos.le
  · obtain ⟨F, hFsub, hFcard⟩ := Finset.exists_subset_card_eq (s := dyadicBlockFinset n)
      (n := 2 ^ ((n : ℕ) - 1) / l) (by rw [card_dyadicBlockFinset]; exact Nat.div_le_self _ l)
    rw [← hFcard, ← hsum_eq hFsub]
    exact sum_le_rapidBlockSeminorm (mem_rapidBlockAdmissible_iff.mpr ⟨hFsub, hFcard.le⟩) _

theorem rapidBlockSeminorm_rapidAvgVec_of_ne {m n : ℕ+} (hmn : m ≠ n) (l : ℕ) :
    rapidBlockSeminorm m l (rapidAvgVec n) = 0 :=
  rapidBlockSeminorm_eq_zero_of_eq_zero fun _ hk ↦
    rapidAvgVec_apply_of_notMem fun hkn ↦
      hmn ((mem_dyadicBlockFinset_iff_dyadicBlockOf_eq.mp hk).symm.trans
        (mem_dyadicBlock_iff_dyadicBlockOf_eq.mp hkn))

@[simp]
theorem norm_rapidAvgVec (n : ℕ+) : ‖rapidAvgVec n‖ = 1 := by
  refine le_antisymm ?_ ?_
  · rw [rapidAvgVec_def, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < (2 ^ ((n : ℕ) - 1) : ℝ)⁻¹)]
    calc (2 ^ ((n : ℕ) - 1) : ℝ)⁻¹ *
          ‖∑ k ∈ dyadicBlockFinset n, CombSpace.basisVec rapidFarahFamily k‖
        ≤ (2 ^ ((n : ℕ) - 1) : ℝ)⁻¹ *
            ∑ k ∈ dyadicBlockFinset n, ‖CombSpace.basisVec rapidFarahFamily k‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ = 1 := by simp
  · have h := rapidBlockSeminorm_le_norm n 1 (rapidAvgVec n)
    rwa [rapidBlockSeminorm_rapidAvgVec_same, Nat.div_one, Nat.cast_pow, Nat.cast_ofNat,
      div_self (by positivity : (2 ^ ((n : ℕ) - 1) : ℝ) ≠ 0)] at h

/-- Combinatorial failure of $(U_S)$ (`ZOO-fin.tex:581`): for every $A \in \overline{\mathrm{rFh}}$,
$|A \cap I_n| / |I_n| \to 0$ as $n \to \infty$. -/
theorem tendsto_ncard_inter_dyadicBlock_div_of_mem_cantorClosure
    {A : Set ℕ+} (hA : A ∈ cantorClosure rapidFarahFamily) :
    Tendsto (fun m : ℕ ↦ ((A ∩ dyadicBlock m.succPNat).ncard : ℝ) / (2 ^ m : ℝ))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let H : Set ℕ+ := {n : ℕ+ | (A ∩ dyadicBlock n).Nonempty}
  by_cases hHfin : H.Finite
  · refine ⟨hHfin.toFinset.sup (fun n : ℕ+ ↦ (n : ℕ)) + 1, fun m hm ↦ ?_⟩
    have hnot : m.succPNat ∉ H := fun hmem ↦ by
      have hsup := Finset.le_sup (f := fun n : ℕ+ ↦ (n : ℕ)) (hHfin.mem_toFinset.mpr hmem)
      have hm_coe : (m.succPNat : ℕ) = m + 1 := rfl
      omega
    simpa [Set.not_nonempty_iff_eq_empty.mp hnot, Real.dist_eq] using hε
  · have hHinf : H.Infinite := hHfin
    let K : ℕ := ⌈(1 / ε : ℝ)⌉₊ + 1
    obtain ⟨S, hSH, hScard⟩ := hHinf.exists_subset_card_eq K
    refine ⟨S.sup (fun n : ℕ+ ↦ (n : ℕ)) + 1, fun m hm ↦ ?_⟩
    let nm := m.succPNat
    have hgt : ∀ s ∈ S, s < nm := fun s hs ↦ by
      change (s : ℕ) < m + 1
      have := Finset.le_sup (f := fun n : ℕ+ ↦ (n : ℕ)) hs; omega
    choose wit hwit using fun s : S ↦ hSH s.2
    let J : Finset ℕ+ := dyadicBlockFinset nm ∪ S.attach.image wit
    obtain ⟨C, hC, hCA⟩ := mem_cantorClosure_iff_finset.mp hA J
    rcases mem_rapidFarahFamily_iff.mp hC with ⟨hCfin, hCcard⟩
    have hAC_eq : A ∩ dyadicBlock nm = C ∩ dyadicBlock nm := by
      ext u; simp only [Set.mem_inter_iff]
      exact ⟨fun ⟨huA, hunm⟩ ↦ ⟨(hCA u (Finset.mem_union_left _ (by simpa using hunm))).mpr huA,
        hunm⟩, fun ⟨huC, hunm⟩ ↦ ⟨(hCA u (Finset.mem_union_left _ (by simpa using hunm))).mp huC,
        hunm⟩⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    by_cases hne : (C ∩ dyadicBlock nm).Nonempty
    · have hnm_hit : nm ∈ Set.range ((hitBlocks C).orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin, Finset.mem_coe, mem_hitBlocks_iff hCfin]; exact hne
      rcases hnm_hit with ⟨i, hi_eq⟩
      have hS_sub : S ⊆ (hitBlocks C).filter (· < nm) := fun s hs ↦
        Finset.mem_filter.mpr ⟨(mem_hitBlocks_iff hCfin).mpr ⟨wit ⟨s, hs⟩,
          (hCA _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_attach _ _)))).mpr (hwit ⟨s, hs⟩).1,
          (hwit ⟨s, hs⟩).2⟩, hgt s hs⟩
      have hKi : K ≤ i.1 := by
        rw [← hScard, orderEmbOfFin_val_eq_card_filter_lt (hitBlocks C) i, hi_eq]
        exact Finset.card_le_card hS_sub
      have hcard_le : (A ∩ dyadicBlock nm).ncard ≤ 2 ^ m / (i.1 + 1) := by
        rw [hAC_eq]; simpa [nm, hi_eq] using hCcard i
      have hdiv_le : ((A ∩ dyadicBlock nm).ncard : ℝ) / (2 ^ m : ℝ) ≤ 1 / (i.1 + 1 : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        exact_mod_cast (Nat.mul_comm _ _).trans_le
          ((Nat.mul_le_mul_left _ hcard_le).trans (Nat.mul_div_le _ _))
      have hKlt : 1 / ε < (i.1 + 1 : ℝ) := by
        have hceil : 1 / ε ≤ (⌈(1 / ε : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
        have h1 : (⌈(1 / ε : ℝ)⌉₊ : ℝ) + 1 < (i.1 + 1 : ℝ) := by
          exact_mod_cast (by omega : K < i.1 + 1)
        linarith
      exact hdiv_le.trans_lt ((div_lt_iff₀ (by positivity)).mpr
        (((div_lt_iff₀ hε).mp hKlt).trans_eq (mul_comm _ _)))
    · rw [hAC_eq, Set.not_nonempty_iff_eq_empty.mp hne]; simpa using hε

private theorem fin_val_le_orderEmbOfFin (S : Finset ℕ) :
    ∀ (k : ℕ) (hk : k < S.card), k ≤ S.orderEmbOfFin rfl ⟨k, hk⟩
  | 0, _ => Nat.zero_le _
  | k + 1, hk => by
    have hk' : k < S.card := Nat.lt_of_succ_lt hk
    have ih := fin_val_le_orderEmbOfFin S k hk'
    have hlt : S.orderEmbOfFin rfl ⟨k, hk'⟩ < S.orderEmbOfFin rfl ⟨k + 1, hk⟩ :=
      (S.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
    omega

theorem norm_sum_signed_rapidAvgVec_le {m : ℕ → ℕ+} (hm : StrictMono m)
    {σ : ℕ → ℝ} (hσ : ∀ j, |σ j| ≤ 1) (K : ℕ) :
    ‖∑ j ∈ Finset.range K, σ j • rapidAvgVec (m j)‖ ≤
      ∑ j ∈ Finset.range K, 1 / ((j : ℝ) + 1) := by
  classical
  let v := ∑ j ∈ Finset.range K, σ j • rapidAvgVec (m j)
  rw [norm_rapidFarah_eq_iSup v]
  refine ciSup_le fun nseq ↦ ?_
  by_cases hn : StrictMono nseq
  · have : Nonempty (StrictMono nseq) := ⟨hn⟩
    refine ciSup_le fun _ ↦ ?_
    let Mset : Finset ℕ+ := (Finset.range K).image m
    let N : ℕ := Mset.sup fun b : ℕ+ ↦ (b : ℕ)
    have hzero_of_notMem {k : ℕ} (hk : nseq k ∉ Mset) :
        rapidBlockSeminorm (nseq k) (k + 1) v = 0 := by
      refine rapidBlockSeminorm_eq_zero_of_eq_zero fun u hu ↦ ?_
      simp only [v, CombSpace.sum_apply, CombSpace.smul_apply]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hunot : u ∉ dyadicBlock (m j) := fun hum ↦ hk <| by
        have heq := (mem_dyadicBlockFinset_iff_dyadicBlockOf_eq.mp hu).symm.trans
          (mem_dyadicBlock_iff_dyadicBlockOf_eq.mp hum)
        exact heq ▸ Finset.mem_image_of_mem m hj
      rw [rapidAvgVec_apply_of_notMem hunot, mul_zero]
    have htsum : (∑' k : ℕ, rapidBlockSeminorm (nseq k) (k + 1) v) =
        ∑ k ∈ Finset.range N, rapidBlockSeminorm (nseq k) (k + 1) v :=
      tsum_eq_sum fun k hk ↦ hzero_of_notMem fun hmem ↦ by
        have h1 := strictMono_pnat_ge hn k
        have h2 := Finset.le_sup (f := fun b : ℕ+ ↦ (b : ℕ)) hmem
        have h3 := Nat.not_lt.mp (Finset.mem_range.not.mp hk)
        omega
    let S : Finset ℕ := (Finset.range N).filter fun k ↦ nseq k ∈ Mset
    have hsum_S : ∑ k ∈ Finset.range N, rapidBlockSeminorm (nseq k) (k + 1) v =
        ∑ k ∈ S, rapidBlockSeminorm (nseq k) (k + 1) v :=
      (Finset.sum_filter_of_ne fun k _ hne ↦ by
        by_contra hk; exact hne (hzero_of_notMem hk)).symm
    let r := S.card
    have hrK : r ≤ K := by
      have hcard_img : (S.image nseq).card ≤ Mset.card := Finset.card_le_card fun b hb ↦ by
        rcases Finset.mem_image.mp hb with ⟨k, hkS, rfl⟩; exact (Finset.mem_filter.mp hkS).2
      rw [Finset.card_image_of_injective _ hn.injective] at hcard_img
      exact hcard_img.trans (Finset.card_image_le.trans (by simp))
    rw [htsum, hsum_S]
    have hreord : ∑ k ∈ S, rapidBlockSeminorm (nseq k) (k + 1) v =
        ∑ t : Fin r, rapidBlockSeminorm (nseq (S.orderEmbOfFin rfl t))
          (S.orderEmbOfFin rfl t + 1) v := by
      refine (Finset.sum_nbij (fun t : Fin r ↦ S.orderEmbOfFin rfl t)
        (fun t _ ↦ Finset.orderEmbOfFin_mem S rfl t)
        (fun _ _ _ _ h ↦ (S.orderEmbOfFin rfl).injective h)
        (fun k hk ↦ ?_) (fun _ _ ↦ rfl)).symm
      have hmem : k ∈ Set.range (S.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact hk
      rcases hmem with ⟨t, rfl⟩
      exact ⟨t, Finset.mem_univ t, rfl⟩
    have hterm (t : Fin r) : rapidBlockSeminorm (nseq (S.orderEmbOfFin rfl t))
        (S.orderEmbOfFin rfl t + 1) v ≤ 1 / ((t.1 : ℝ) + 1) := by
      let k := S.orderEmbOfFin rfl t
      have hk_ge : t.1 ≤ k := fin_val_le_orderEmbOfFin S t.1 t.2
      rcases Finset.mem_image.mp (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S rfl t)).2 with
        ⟨j, hjK, hmj⟩
      have hcongr : rapidBlockSeminorm (nseq k) (k + 1) v =
          rapidBlockSeminorm (m j) (k + 1) (σ j • rapidAvgVec (m j)) := by
        rw [← hmj]
        refine rapidBlockSeminorm_congr fun u hu ↦ ?_
        simp only [v, CombSpace.sum_apply, CombSpace.smul_apply]
        rw [Finset.sum_eq_single j]
        · rfl
        · intro j' _ hj'j
          rw [rapidAvgVec_apply_of_notMem (fun hum' ↦ hj'j (hm.injective
            ((mem_dyadicBlock_iff_dyadicBlockOf_eq.mp hum').symm.trans
              (mem_dyadicBlockFinset_iff_dyadicBlockOf_eq.mp hu)))), mul_zero]
        · intro hnot; exact absurd hjK hnot
      rw [hcongr, rapidBlockSeminorm_smul, rapidBlockSeminorm_rapidAvgVec_same]
      have hdiv_le : ((2 ^ ((m j : ℕ) - 1) / (k + 1) : ℕ) : ℝ) /
          (2 ^ ((m j : ℕ) - 1) : ℝ) ≤ 1 / ((k : ℝ) + 1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        exact_mod_cast (Nat.mul_comm _ _).trans_le (Nat.mul_div_le _ _)
      calc |σ j| * (((2 ^ ((m j : ℕ) - 1) / (k + 1) : ℕ) : ℝ) / (2 ^ ((m j : ℕ) - 1) : ℝ))
          ≤ 1 * (1 / ((k : ℝ) + 1)) := mul_le_mul (hσ j) hdiv_le (by positivity) zero_le_one
        _ ≤ 1 / ((t.1 : ℝ) + 1) := by
            rw [one_mul]
            exact one_div_le_one_div_of_le (by positivity)
              (by exact_mod_cast Nat.add_le_add_right hk_ge 1)
    calc ∑ k ∈ S, rapidBlockSeminorm (nseq k) (k + 1) v
        ≤ ∑ t : Fin r, 1 / ((t.1 : ℝ) + 1) :=
          hreord.trans_le (Finset.sum_le_sum fun t _ ↦ hterm t)
      _ = ∑ t ∈ Finset.range r, 1 / ((t : ℝ) + 1) :=
          Fin.sum_univ_eq_sum_range (fun t ↦ 1 / ((t : ℝ) + 1)) r
      _ ≤ ∑ t ∈ Finset.range K, 1 / ((t : ℝ) + 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hrK) fun _ _ _ ↦ by positivity
  · have : IsEmpty (StrictMono nseq) := ⟨hn⟩
    rw [Real.iSup_of_isEmpty]; exact Finset.sum_nonneg fun _ _ ↦ by positivity

theorem tendsto_weak_of_harmonic_signed_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : ℕ → E}
    (hub : ∀ (m : ℕ → ℕ), StrictMono m → ∀ (σ : ℕ → ℝ), (∀ j, |σ j| ≤ 1) → ∀ K : ℕ,
      ‖∑ j ∈ Finset.range K, σ j • u (m j)‖ ≤ ∑ j ∈ Finset.range K, 1 / ((j : ℝ) + 1)) :
    Tendsto (fun k : ℕ ↦ toWeakSpace ℝ E (u k)) atTop (𝓝 0) := by
  change Tendsto (fun k : ℕ ↦ toWeakSpace ℝ E (u k)) atTop (𝓝 (toWeakSpace ℝ E 0))
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro f
  rw [map_zero, Metric.tendsto_atTop]
  intro ε hε
  by_contra hnot; push Not at hnot
  have hinf : {k : ℕ | ε ≤ |f (u k)|}.Infinite := Set.infinite_iff_exists_gt.mpr fun a ↦ by
    obtain ⟨k, hka, hkε⟩ := hnot (a + 1); exact ⟨k, by simpa [Real.dist_eq] using hkε, by omega⟩
  let M : ℕ := ⌈2 * ‖f‖ / ε⌉₊ + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  let K : ℕ := M * M
  have hK_pos : 0 < K := Nat.mul_pos hM_pos hM_pos
  obtain ⟨S, hS_sub, hScard⟩ := hinf.exists_subset_card_eq K
  have hSne : S.Nonempty := Finset.card_pos.mp (hScard ▸ hK_pos)
  let m : ℕ → ℕ := fun j ↦
    if hj : j < K then S.orderEmbOfFin hScard ⟨j, hj⟩ else S.max' hSne + (j + 1)
  have hm : StrictMono m := fun a b hab ↦ by
    by_cases ha : a < K <;> by_cases hb : b < K
    · simp only [m, ha, hb, ↓reduceDIte]
      exact (S.orderEmbOfFin hScard).strictMono (Fin.mk_lt_mk.mpr hab)
    · simp only [m, ha, hb, ↓reduceDIte]
      have := Finset.le_max' S _ (Finset.orderEmbOfFin_mem S hScard ⟨a, ha⟩); omega
    · omega
    · simp only [m, ha, hb, ↓reduceDIte]; omega
  let σ : ℕ → ℝ := fun j ↦ if 0 ≤ f (u (m j)) then 1 else -1
  have hσ : ∀ j, |σ j| ≤ 1 := fun j ↦ by simp only [σ]; split_ifs <;> norm_num
  let w : E := (K : ℝ)⁻¹ • ∑ j ∈ Finset.range K, σ j • u (m j)
  have hfw_ge : ε ≤ f w := by
    rw [show f w = (K : ℝ)⁻¹ * ∑ j ∈ Finset.range K, σ j * f (u (m j)) by
      simp [w, map_smul, map_sum]]
    refine (le_inv_mul_iff₀ (Nat.cast_pos.mpr hK_pos)).mpr ?_
    calc (K : ℝ) * ε = ∑ _j ∈ Finset.range K, ε := by simp
      _ ≤ ∑ j ∈ Finset.range K, σ j * f (u (m j)) := Finset.sum_le_sum fun j hj ↦ by
          have hjK : j < K := Finset.mem_range.mp hj
          have hge : ε ≤ |f (u (m j))| := hS_sub (by
            simp only [m, hjK, ↓reduceDIte]; exact Finset.orderEmbOfFin_mem S hScard ⟨j, hjK⟩)
          have habs_eq : σ j * f (u (m j)) = |f (u (m j))| := by
            simp only [σ]; split_ifs with h0
            · rw [one_mul, abs_of_nonneg h0]
            · rw [neg_one_mul, abs_of_neg (not_le.mp h0)]
          linarith
  have hharm_le : ∑ j ∈ Finset.range K, 1 / ((j : ℝ) + 1) ≤ 2 * (M : ℝ) := by
    have hsplit : Finset.range K = Finset.range M ∪ Finset.Ico M K := by
      rw [Finset.range_eq_Ico K, Finset.range_eq_Ico M,
        ← Finset.Ico_union_Ico_eq_Ico (Nat.zero_le M) (Nat.le_mul_self M)]
    have hdisj : Disjoint (Finset.range M) (Finset.Ico M K) :=
      Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
        have := Finset.mem_range.mp hj1; have := (Finset.mem_Ico.mp hj2).1; omega
    rw [hsplit, Finset.sum_union hdisj]
    have h1 : ∑ j ∈ Finset.range M, 1 / ((j : ℝ) + 1) ≤ (M : ℝ) :=
      (Finset.sum_le_sum fun j _ ↦ div_le_one_of_le₀
        (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by positivity)).trans_eq (by simp)
    have h2 : ∑ j ∈ Finset.Ico M K, 1 / ((j : ℝ) + 1) ≤ (M : ℝ) := by
      calc ∑ j ∈ Finset.Ico M K, 1 / ((j : ℝ) + 1)
          ≤ ∑ _j ∈ Finset.Ico M K, 1 / (M : ℝ) := Finset.sum_le_sum fun j hj ↦ by
            have hjM := (Finset.mem_Ico.mp hj).1
            exact one_div_le_one_div_of_le (Nat.cast_pos.mpr hM_pos)
              (by exact_mod_cast (by omega : M ≤ j + 1))
        _ = ((K - M : ℕ) : ℝ) / (M : ℝ) := by simp [Nat.card_Ico, div_eq_mul_inv]
        _ ≤ ((M * M : ℕ) : ℝ) / (M : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le K M) (Nat.cast_nonneg M)
        _ = (M : ℝ) := by push_cast; exact mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hM_pos).ne'
    linarith
  have hw_norm : ‖w‖ ≤ 2 / (M : ℝ) := by
    have hK_nn : (0 : ℝ) ≤ (K : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg K)
    have hM_pos' : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    calc ‖w‖ = (K : ℝ)⁻¹ * ‖∑ j ∈ Finset.range K, σ j • u (m j)‖ := by
          rw [show w = (K : ℝ)⁻¹ • ∑ j ∈ Finset.range K, σ j • u (m j) from rfl,
            norm_smul, Real.norm_eq_abs, abs_of_nonneg hK_nn]
      _ ≤ (K : ℝ)⁻¹ * (2 * (M : ℝ)) :=
          mul_le_mul_of_nonneg_left ((hub m hm σ hσ K).trans hharm_le) hK_nn
      _ = 2 / (M : ℝ) := by rw [show (K : ℝ) = (M : ℝ) * (M : ℝ) by simp [K]]; field_simp
  have hop : |f w| ≤ ‖f‖ * ‖w‖ := by simpa [Real.norm_eq_abs] using f.le_opNorm w
  have hfw_le : f w ≤ ‖f‖ * (2 / (M : ℝ)) := (le_abs_self (f w)).trans
    (hop.trans (mul_le_mul_of_nonneg_left hw_norm (norm_nonneg f)))
  have hlt_eps : ‖f‖ * (2 / (M : ℝ)) < ε := by
    have hM_gt : 2 * ‖f‖ / ε < (M : ℝ) := by
      have hceil : 2 * ‖f‖ / ε ≤ (⌈2 * ‖f‖ / ε⌉₊ : ℝ) := Nat.le_ceil _
      have h1 : (M : ℝ) = (⌈2 * ‖f‖ / ε⌉₊ : ℝ) + 1 := by simp [M]
      linarith
    rw [mul_div_assoc', div_lt_iff₀ (Nat.cast_pos.mpr hM_pos)]
    linarith [(div_lt_iff₀ hε).mp hM_gt]
  linarith

/-- The normalized dyadic block averages $(x_n)_{n \ge 1}$ are weakly null in $X_{\mathrm{rFh}}$. -/
theorem tendsto_toWeakSpace_rapidAvgVec :
    Tendsto (fun k : ℕ ↦
      toWeakSpace ℝ (CombSpace rapidFarahFamily) (rapidAvgVec k.succPNat)) atTop (𝓝 0) :=
  tendsto_weak_of_harmonic_signed_bound fun m hm _σ hσ K ↦
    norm_sum_signed_rapidAvgVec_le (m := fun j ↦ (m j).succPNat)
      (fun _ _ hab ↦ Nat.add_lt_add_right (hm hab) 1) hσ K

/-- $X_{\mathrm{rFh}}$ fails the Schur property (`ZOO-fin.tex:581`). -/
theorem not_hasSchurProperty_rapidFarah :
    ¬ NormedSpace.HasSchurProperty ℝ (CombSpace rapidFarahFamily) := fun hschur ↦ by
  have htend := ((NormedSpace.hasSchurProperty_iff_tendsto_zero.mp hschur)
    tendsto_toWeakSpace_rapidAvgVec).norm
  simp only [norm_rapidAvgVec, norm_zero] at htend
  exact zero_ne_one (tendsto_nhds_unique htend tendsto_const_nhds)

/-! ### 4. Technical Claim and $\ell_1$-saturation of $X_{\mathrm{rFh}}$ -/

theorem exists_seq_of_step {α : Type*} (a₀ : α) {R : ℕ → α → α → Prop}
    (hR : ∀ n a, ∃ b, R n a b) :
    ∃ f : ℕ → α, f 0 = a₀ ∧ ∀ n, R n (f n) (f (n + 1)) := by
  choose nxt hnxt using hR
  exact ⟨fun n ↦ Nat.rec a₀ (fun k prev ↦ nxt k prev) n, rfl, fun n ↦ hnxt n _⟩

/-- Union of the first $s$ dyadic blocks $\bigcup_{n=1}^s I_n$ as a `Finset ℕ+`. -/
def initBlockCoords (s : ℕ) : Finset ℕ+ :=
  (Finset.range s).biUnion fun k ↦ dyadicBlockFinset k.succPNat

@[simp]
theorem mem_initBlockCoords_iff {s : ℕ} {u : ℕ+} :
    u ∈ initBlockCoords s ↔ (dyadicBlockOf u : ℕ) ≤ s := by
  simp only [initBlockCoords, Finset.mem_biUnion, Finset.mem_range,
    mem_dyadicBlockFinset_iff_dyadicBlockOf_eq]
  refine ⟨fun ⟨k, hks, hku⟩ ↦ ?_, fun hle ↦ ?_⟩
  · have h1 : (dyadicBlockOf u : ℕ) = k + 1 := congrArg (fun z : ℕ+ ↦ (z : ℕ)) hku
    omega
  · have hpos := (dyadicBlockOf u).pos
    refine ⟨(dyadicBlockOf u : ℕ) - 1, by omega, PNat.eq ?_⟩
    change (dyadicBlockOf u : ℕ) = ((dyadicBlockOf u : ℕ) - 1) + 1
    exact (Nat.sub_add_cancel hpos).symm

theorem tendsto_projCLM_initBlockCoords (x : CombSpace rapidFarahFamily) :
    Tendsto (fun s : ℕ ↦ CombSpace.projCLM rapidFarahFamily (initBlockCoords s : Set ℕ+) x)
      atTop (𝓝 x) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨E₀, hE₀⟩ := Metric.tendsto_atTop.mp (CombSpace.tendsto_projCLM_finset rapidFarahFamily x)
    ε hε
  refine ⟨E₀.sup fun u ↦ (dyadicBlockOf u : ℕ), fun s hs ↦ hE₀ (initBlockCoords s) fun u hu ↦ ?_⟩
  exact mem_initBlockCoords_iff.mpr
    ((Finset.le_sup (f := fun w ↦ (dyadicBlockOf w : ℕ)) hu).trans hs)

/-- A normalized sequence $(x_m)_{m \in \mathbb{N}}$ in $X_{\mathrm{rFh}}$ supported on finite
consecutive nonempty dyadic block sets $D_0 < D_1 < \dots$ (`ZOO-fin.tex:607`). -/
def IsRapidBlockSeq (x : ℕ → CombSpace rapidFarahFamily) (D : ℕ → Finset ℕ+) : Prop :=
  (∀ m : ℕ, (D m).Nonempty) ∧
    (∀ ⦃m₁ m₂ : ℕ⦄, m₁ < m₂ → ∀ a ∈ D m₁, ∀ b ∈ D m₂, a < b) ∧
    (∀ (m : ℕ) (u : ℕ+), x m u ≠ 0 → dyadicBlockOf u ∈ D m) ∧
    (∀ m : ℕ, ‖x m‖ = 1)

theorem isRapidBlockSeq_def (x : ℕ → CombSpace rapidFarahFamily) (D : ℕ → Finset ℕ+) :
    IsRapidBlockSeq x D = ((∀ m : ℕ, (D m).Nonempty) ∧
      (∀ ⦃m₁ m₂ : ℕ⦄, m₁ < m₂ → ∀ a ∈ D m₁, ∀ b ∈ D m₂, a < b) ∧
      (∀ (m : ℕ) (u : ℕ+), x m u ≠ 0 → dyadicBlockOf u ∈ D m) ∧
      (∀ m : ℕ, ‖x m‖ = 1)) := by rfl

@[simp, grind =]
theorem isRapidBlockSeq_iff {x : ℕ → CombSpace rapidFarahFamily} {D : ℕ → Finset ℕ+} :
    IsRapidBlockSeq x D ↔ (∀ m : ℕ, (D m).Nonempty) ∧
      (∀ ⦃m₁ m₂ : ℕ⦄, m₁ < m₂ → ∀ a ∈ D m₁, ∀ b ∈ D m₂, a < b) ∧
      (∀ (m : ℕ) (u : ℕ+), x m u ≠ 0 → dyadicBlockOf u ∈ D m) ∧
      (∀ m : ℕ, ‖x m‖ = 1) := by rfl

theorem isRapidBlockSeq_block_ge {x : ℕ → CombSpace rapidFarahFamily} {D : ℕ → Finset ℕ+}
    (hx : IsRapidBlockSeq x D) : ∀ (m : ℕ), ∀ a ∈ D m, m + 1 ≤ (a : ℕ)
  | 0, a, _ => a.pos
  | m + 1, a, ha => by
    rcases isRapidBlockSeq_iff.mp hx with ⟨hne, hlt, -, -⟩
    obtain ⟨a₀, ha₀⟩ := hne m
    have hprev := isRapidBlockSeq_block_ge hx m a₀ ha₀
    have hab : (a₀ : ℕ) < (a : ℕ) := hlt (Nat.lt_succ_self m) a₀ ha₀ a ha
    omega

theorem sum_range_rapidBlockSeminorm_le_norm (v : CombSpace rapidFarahFamily)
    {nseq : ℕ → ℕ+} (hnseq : StrictMono nseq) (M : ℕ) :
    (∑ k ∈ Finset.range M, rapidBlockSeminorm (nseq k) (k + 1) v) ≤ ‖v‖ := by
  have hsum := summable_rapidBlockSeminorm_of_strictMono v hnseq
  have htsum := hsum.sum_le_tsum (Finset.range M) fun _ _ ↦ rapidBlockSeminorm_nonneg _ _ _
  have hle : ∑' k : ℕ, ENNReal.ofReal (rapidBlockSeminorm (nseq k) (k + 1) v) ≤
      combENorm rapidFarahFamily v := by
    rw [combENorm_rapidFarahFamily_eq]
    exact le_iSup₂ (f := fun (s : ℕ → ℕ+) _ ↦
      ∑' k : ℕ, ENNReal.ofReal (rapidBlockSeminorm (s k) (k + 1) v)) nseq hnseq
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ rapidBlockSeminorm_nonneg _ _ _) hsum,
    ← CombSpace.ofReal_norm rapidFarahFamily v,
    ENNReal.ofReal_le_ofReal_iff (norm_nonneg v)] at hle
  exact htsum.trans hle

private theorem sum_orderEmb_rapidBlockSeminorm_le_norm (L : Finset ℕ+)
    (v : CombSpace rapidFarahFamily) :
    (∑ i : Fin L.card, rapidBlockSeminorm (L.orderEmbOfFin rfl i) (i.1 + 1) v) ≤ ‖v‖ := by
  refine (le_of_eq ?_).trans
    (sum_range_rapidBlockSeminorm_le_norm v (strictMono_extendFinsetOrderEmb L) L.card)
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [extendFinsetOrderEmb]
  split_ifs with hk <;> [rfl; exact absurd i.2 hk]

theorem exists_finset_norm_eq_sum_rapidBlockSeminorm {v : CombSpace rapidFarahFamily}
    {B : Finset ℕ+} (hsupp : ∀ u : ℕ+, v u ≠ 0 → dyadicBlockOf u ∈ B) (hnorm : ‖v‖ = 1) :
    ∃ L ⊆ B, L.Nonempty ∧
      (∑ i : Fin L.card, rapidBlockSeminorm (L.orderEmbOfFin rfl i) (i.1 + 1) v) = 1 := by
  let g : Finset ℕ+ → ℝ := fun L ↦
    ∑ i : Fin L.card, rapidBlockSeminorm (L.orderEmbOfFin rfl i) (i.1 + 1) v
  obtain ⟨L₀, hL₀_mem, hL₀_max⟩ := B.powerset.exists_max_image g
    ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset B)⟩
  have hg0 : g ∅ = 0 := Finset.sum_eq_zero fun i _ ↦ absurd i.2 (Nat.not_lt_zero i.1)
  have hg_le : g L₀ ≤ 1 := (sum_orderEmb_rapidBlockSeminorm_le_norm L₀ v).trans_eq hnorm
  have hg_ge : 1 ≤ g L₀ := by
    have hg_nn : 0 ≤ g L₀ := hg0.symm.trans_le (hL₀_max ∅ (Finset.mem_powerset.mpr (by simp)))
    rw [← hnorm, CombSpace.norm_le_iff hg_nn,
      combENorm_eq_iSup_of_forall_finite (fun _ hF ↦ IsFHC.finite hF)]
    refine iSup₂_le fun F hF ↦ ENNReal.ofReal_le_ofReal ?_
    classical
    let F' := F.filter fun u ↦ dyadicBlockOf u ∈ B
    have hF'_mem : (F' : Set ℕ+) ∈ rapidFarahFamily :=
      IsHereditary.subset_mem (fun u hu ↦ (Finset.mem_filter.mp hu).1) hF
    have hsum_eq : ∑ u ∈ F, |v u| = ∑ u ∈ F', |v u| :=
      (Finset.sum_filter_of_ne fun u _ hne ↦ by
        by_contra huB; exact hne (abs_eq_zero.mpr (not_imp_comm.mp (hsupp u) huB))).symm
    have hLB : hitBlocks (F' : Set ℕ+) ⊆ B := by
      rw [hitBlocks_coe_finset]
      intro b hb; rcases Finset.mem_image.mp hb with ⟨u, hu, rfl⟩; exact (Finset.mem_filter.mp hu).2
    exact (hsum_eq.trans_le (sum_abs_le_sum_hitBlocks hF'_mem v)).trans
      (hL₀_max _ (Finset.mem_powerset.mpr hLB))
  have hg_eq : g L₀ = 1 := le_antisymm hg_le hg_ge
  have hne : L₀.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, hg0] at hg_eq
    norm_num at hg_eq
  exact ⟨L₀, Finset.mem_powerset.mp hL₀_mem, hne, hg_eq⟩

private theorem two_mul_add_one_le_sq : ∀ m : ℕ, 2 * (m + 3) + 1 ≤ (m + 3) ^ 2
  | 0 => by decide
  | m + 1 => by have ih := two_mul_add_one_le_sq m; nlinarith

theorem sq_le_two_pow_succ : ∀ a : ℕ, a ^ 2 ≤ 2 ^ (a + 1)
  | 0 | 1 | 2 | 3 => by decide
  | m + 4 => by
    have ih := sq_le_two_pow_succ (m + 3)
    have hlin := two_mul_add_one_le_sq m
    have hpow : 2 ^ (m + 5) = 2 * 2 ^ (m + 4) := by ring
    nlinarith

private theorem concat_mem_rapidFarahFamily {s : ℕ} {Fz : Finset ℕ+}
    (hFz : (Fz : Set ℕ+) ∈ rapidFarahFamily) (hFz_le : ∀ u ∈ Fz, (dyadicBlockOf u : ℕ) ≤ s)
    {L : Finset ℕ+} (hL_gt : ∀ b ∈ L, s < (b : ℕ)) {G : Fin L.card → Finset ℕ+}
    (hG : ∀ t : Fin L.card, G t ∈ rapidBlockAdmissible (L.orderEmbOfFin rfl t) (s + t.1 + 1)) :
    (((Fz ∪ Finset.univ.biUnion G : Finset ℕ+) : Set ℕ+) ∈ rapidFarahFamily) := by
  let b := L.orderEmbOfFin rfl
  let F : Finset ℕ+ := Fz ∪ Finset.univ.biUnion G
  have hhit_Fz_le : ∀ c ∈ hitBlocks (Fz : Set ℕ+), (c : ℕ) ≤ s := by
    rw [hitBlocks_coe_finset]
    intro c hc; rcases Finset.mem_image.mp hc with ⟨u, hu, rfl⟩; exact hFz_le u hu
  have hhit_F_sub : hitBlocks (F : Set ℕ+) ⊆ hitBlocks (Fz : Set ℕ+) ∪ L := by
    rw [hitBlocks_coe_finset, hitBlocks_coe_finset]
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨u, huF, rfl⟩
    rcases Finset.mem_union.mp huF with huFz | huG
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ huFz)
    · rcases Finset.mem_biUnion.mp huG with ⟨t, -, huGt⟩
      rw [mem_dyadicBlockFinset_iff_dyadicBlockOf_eq.mp
        ((mem_rapidBlockAdmissible_iff.mp (hG t)).1 huGt)]
      exact Finset.mem_union_right _ (Finset.orderEmbOfFin_mem L rfl t)
  refine mem_rapidFarahFamily_iff.mpr ⟨F.finite_toSet, fun idx ↦ ?_⟩
  set m := (hitBlocks (F : Set ℕ+)).orderEmbOfFin rfl idx
  have hm_hit : m ∈ hitBlocks (F : Set ℕ+) := Finset.orderEmbOfFin_mem _ rfl idx
  by_cases hms : (m : ℕ) ≤ s
  · have hF_inter : ((F : Set ℕ+) ∩ dyadicBlock m) = ((Fz : Set ℕ+) ∩ dyadicBlock m) := by
      ext u
      simp only [F, Finset.coe_union, Set.mem_inter_iff, Set.mem_union, Finset.mem_coe]
      refine ⟨fun ⟨hu, hum⟩ ↦ ⟨hu.resolve_right fun huG ↦ ?_, hum⟩,
        fun ⟨hu, hum⟩ ↦ ⟨Or.inl hu, hum⟩⟩
      rcases Finset.mem_biUnion.mp huG with ⟨t, -, huGt⟩
      have hbt : b t = m := (mem_dyadicBlockFinset_iff_dyadicBlockOf_eq.mp
        ((mem_rapidBlockAdmissible_iff.mp (hG t)).1 huGt)).symm.trans
        (mem_dyadicBlock_iff_dyadicBlockOf_eq.mp hum)
      have := hbt ▸ hL_gt (b t) (Finset.orderEmbOfFin_mem L rfl t); omega
    have hm_Fz : m ∈ Set.range ((hitBlocks (Fz : Set ℕ+)).orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin, Finset.mem_coe, mem_hitBlocks_iff Fz.finite_toSet,
        ← hF_inter, ← mem_hitBlocks_iff F.finite_toSet]
      exact hm_hit
    rcases hm_Fz with ⟨j, hj_eq⟩
    have hidx_le : idx.1 ≤ j.1 := by
      rw [orderEmbOfFin_val_eq_card_filter_lt (hitBlocks (F : Set ℕ+)) idx,
        orderEmbOfFin_val_eq_card_filter_lt (hitBlocks (Fz : Set ℕ+)) j, hj_eq]
      refine Finset.card_le_card fun c hc ↦ ?_
      rcases Finset.mem_filter.mp hc with ⟨hcF, hcm⟩
      rcases Finset.mem_union.mp (hhit_F_sub hcF) with hcFz | hcL
      · exact Finset.mem_filter.mpr ⟨hcFz, hcm⟩
      · exfalso; have : (c : ℕ) < (m : ℕ) := hcm; have := hL_gt c hcL; omega
    have hj_card := hj_eq ▸ (mem_rapidFarahFamily_iff.mp hFz).2 j
    rw [hF_inter]
    exact hj_card.trans (Nat.div_le_div_left (by omega) (Nat.succ_pos idx.1))
  · have hmL : m ∈ Set.range b := by
      rw [Finset.range_orderEmbOfFin]
      rcases Finset.mem_union.mp (hhit_F_sub hm_hit) with hmFz | hmL
      · exfalso; have := hhit_Fz_le m hmFz; omega
      · exact hmL
    rcases hmL with ⟨t, ht_eq⟩
    have hF_inter : ((F : Set ℕ+) ∩ dyadicBlock m) ⊆ (G t : Set ℕ+) := fun u ⟨huF, hum⟩ ↦ by
      have hud := mem_dyadicBlock_iff_dyadicBlockOf_eq.mp hum
      rcases Finset.mem_union.mp (Finset.mem_coe.mp huF) with huFz | huG
      · exfalso; have := hud ▸ hFz_le u huFz; omega
      · rcases Finset.mem_biUnion.mp huG with ⟨t', -, huGt'⟩
        have hbt' : b t' = b t := (mem_dyadicBlockFinset_iff_dyadicBlockOf_eq.mp
          ((mem_rapidBlockAdmissible_iff.mp (hG t')).1 huGt')).symm.trans (hud.trans ht_eq.symm)
        exact (b.injective hbt') ▸ huGt'
    have hidx_le : idx.1 ≤ s + t.1 := by
      rw [orderEmbOfFin_val_eq_card_filter_lt (hitBlocks (F : Set ℕ+)) idx]
      have hflt_sub : (hitBlocks (F : Set ℕ+)).filter (· < m) ⊆
          hitBlocks (Fz : Set ℕ+) ∪ (Finset.univ.filter fun t' : Fin L.card ↦ t' < t).image b :=
        fun c hc ↦ by
          rcases Finset.mem_filter.mp hc with ⟨hcF, hcm⟩
          rcases Finset.mem_union.mp (hhit_F_sub hcF) with hcFz | hcL
          · exact Finset.mem_union_left _ hcFz
          · have hc_r : c ∈ Set.range b := by rw [Finset.range_orderEmbOfFin]; exact hcL
            rcases hc_r with ⟨t', rfl⟩
            exact Finset.mem_union_right _ (Finset.mem_image_of_mem b
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.lt_iff_lt.mp (ht_eq ▸ hcm)⟩))
      have hcard_Fz : (hitBlocks (Fz : Set ℕ+)).card ≤ s := by
        have hsub_s : hitBlocks (Fz : Set ℕ+) ⊆ (Finset.range s).image Nat.succPNat := fun c hc ↦
          Finset.mem_image.mpr ⟨(c : ℕ) - 1,
            Finset.mem_range.mpr (by have := c.pos; have := hhit_Fz_le c hc; omega),
            PNat.eq (by change ((c : ℕ) - 1) + 1 = (c : ℕ); exact Nat.sub_add_cancel c.pos)⟩
        exact (Finset.card_le_card hsub_s).trans (Finset.card_image_le.trans (by simp))
      exact (Finset.card_le_card hflt_sub).trans ((Finset.card_union_le _ _).trans <| by
        rw [Finset.card_image_of_injective _ b.injective, card_fin_filter_lt]; omega)
    have hncard : ((F : Set ℕ+) ∩ dyadicBlock m).ncard ≤ (G t).card := by
      simpa [Set.ncard_coe_finset] using Set.ncard_le_ncard hF_inter (G t).finite_toSet
    have hGt_card := ht_eq ▸ (mem_rapidBlockAdmissible_iff.mp (hG t)).2
    exact hncard.trans (hGt_card.trans (Nat.div_le_div_left (by omega) (Nat.succ_pos idx.1)))

theorem norm_add_smul_ge_sum_rapidBlockSeminorm {s : ℕ}
    {z v : CombSpace rapidFarahFamily} (hz : ∀ u : ℕ+, z u ≠ 0 → (dyadicBlockOf u : ℕ) ≤ s)
    {L : Finset ℕ+} (hL_gt : ∀ b ∈ L, s < (b : ℕ))
    (hv_supp : ∀ u : ℕ+, v u ≠ 0 → s < (dyadicBlockOf u : ℕ)) (β : ℝ) :
    ‖z‖ + |β| * (∑ t : Fin L.card,
      rapidBlockSeminorm (L.orderEmbOfFin rfl t) (s + t.1 + 1) v) ≤ ‖z + β • v‖ := by
  let Ssum := ∑ t : Fin L.card, rapidBlockSeminorm (L.orderEmbOfFin rfl t) (s + t.1 + 1) v
  suffices h : ∀ (F₀ : Finset ℕ+), (F₀ : Set ℕ+) ∈ rapidFarahFamily →
      (∑ u ∈ F₀, |z u|) + |β| * Ssum ≤ ‖z + β • v‖ by
    have h0 : |β| * Ssum ≤ ‖z + β • v‖ := by
      simpa using h ∅ (by simp [IsFHC.empty_mem])
    have hle_diff : ‖z‖ ≤ ‖z + β • v‖ - |β| * Ssum := by
      rw [CombSpace.norm_le_iff (by linarith),
        combENorm_eq_iSup_of_forall_finite (fun _ hF ↦ IsFHC.finite hF)]
      exact iSup₂_le fun F₀ hF₀ ↦ ENNReal.ofReal_le_ofReal (by linarith [h F₀ hF₀])
    linarith
  intro F₀ hF₀
  classical
  let Fz := F₀.filter (· ∈ initBlockCoords s)
  have hFz_mem : (Fz : Set ℕ+) ∈ rapidFarahFamily :=
    IsHereditary.subset_mem (fun _ hu ↦ (Finset.mem_filter.mp hu).1) hF₀
  have hFz_le : ∀ u ∈ Fz, (dyadicBlockOf u : ℕ) ≤ s := fun u hu ↦
    mem_initBlockCoords_iff.mp (Finset.mem_filter.mp hu).2
  have hz_sum : ∑ u ∈ F₀, |z u| = ∑ u ∈ Fz, |z u| :=
    (Finset.sum_filter_of_ne fun u _ hne ↦ by
      by_contra hus
      exact hne (abs_eq_zero.mpr
        (not_imp_comm.mp (hz u) (mem_initBlockCoords_iff.not.mp hus)))).symm
  choose G hG hG_eq using fun t : Fin L.card ↦
    exists_mem_rapidBlockAdmissible_eq (L.orderEmbOfFin rfl t) (s + t.1 + 1) v
  let F : Finset ℕ+ := Fz ∪ Finset.univ.biUnion G
  have hF_mem : (F : Set ℕ+) ∈ rapidFarahFamily :=
    concat_mem_rapidFarahFamily hFz_mem hFz_le hL_gt hG
  have hdisj_Fz_G : Disjoint Fz (Finset.univ.biUnion G) :=
    Finset.disjoint_left.mpr fun u huFz huG ↦ by
    rcases Finset.mem_biUnion.mp huG with ⟨t, -, huGt⟩
    have hub := mem_dyadicBlockFinset_iff_dyadicBlockOf_eq.mp
      ((mem_rapidBlockAdmissible_iff.mp (hG t)).1 huGt)
    have := hFz_le u huFz; have := hub ▸ hL_gt _ (Finset.orderEmbOfFin_mem L rfl t); omega
  have hdisj_G : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin L.card)) : Set (Fin L.card)) G :=
    fun t₁ _ t₂ _ hne ↦
    Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ hne <| (L.orderEmbOfFin rfl).injective <|
      (mem_dyadicBlockFinset_iff_dyadicBlockOf_eq.mp
        ((mem_rapidBlockAdmissible_iff.mp (hG t₁)).1 hu₁)).symm.trans
      (mem_dyadicBlockFinset_iff_dyadicBlockOf_eq.mp
        ((mem_rapidBlockAdmissible_iff.mp (hG t₂)).1 hu₂))
  have hsum_F : ∑ u ∈ F, |(z + β • v) u| = (∑ u ∈ F₀, |z u|) + |β| * Ssum := by
    rw [hz_sum, Finset.sum_union hdisj_Fz_G, Finset.sum_biUnion hdisj_G]
    congr 1
    · refine Finset.sum_congr rfl fun u huFz ↦ ?_
      simp [not_imp_comm.mp (hv_supp u) (not_lt.mpr (hFz_le u huFz))]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [hG_eq t, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u huGt ↦ ?_
      have hub := mem_dyadicBlockFinset_iff_dyadicBlockOf_eq.mp
        ((mem_rapidBlockAdmissible_iff.mp (hG t)).1 huGt)
      simp [not_imp_comm.mp (hz u)
        (not_le.mpr (hub ▸ hL_gt _ (Finset.orderEmbOfFin_mem L rfl t))), abs_mul]
  have hle_enorm : ENNReal.ofReal (∑ u ∈ F, |(z + β • v) u|) ≤
      combENorm rapidFarahFamily ((z + β • v : CombSpace rapidFarahFamily) : ℕ+ → ℝ) := by
    rw [combENorm_eq_iSup_of_forall_finite (fun _ hH ↦ IsFHC.finite hH)]
    exact le_iSup₂_of_le F hF_mem le_rfl
  rw [← CombSpace.ofReal_norm rapidFarahFamily (z + β • v),
    ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)] at hle_enorm
  linarith


end Papers.arxiv_2404_01733
