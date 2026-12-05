module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Cardó, "Arithmetic and
   $k$-maximality of the cyclic free magma", arXiv:2407.17692 (v1),
   https://arxiv.org/abs/2407.17692, DOI: https://doi.org/10.1007/s00012-019-0608-2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RootedTreeAut
public import Papers.arxiv_2407_17692.PrimeSpectrum

/-!
# Small Prime Sets, $\pm$-Substitutions, and Rooted-Tree Labelizations

This module formalizes reversed and signed magma addition, small additive prime sets of cardinality
$\le 3$, formal $\pm$-terms and substitutions, and rooted-tree labelizations and prime-set
families $\Lambda(T)$ in Section 7 of Carles Cardó, *Arithmetic and $k$-maximality of the cyclic
free magma*
(`arXiv:2407.17692v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2407_17692.FreeAddMagma.revAdd`,
  `Papers.arxiv_2407_17692.FreeAddMagma.pmAdd`,
  `FreeAddMagma.isAddPrimeSet_insert_pmAdd`
- `FreeAddMagma.isAddPrimeSet_encard_zero_iff`, `FreeAddMagma.isAddPrimeSet_encard_one_iff`,
  `FreeAddMagma.isAddPrimeSet_encard_two_iff`, `FreeAddMagma.isAddPrimeSet_encard_three_iff`
- `Papers.arxiv_2407_17692.FreeAddMagma.PmSymbol`,
  `Papers.arxiv_2407_17692.FreeAddMagma.PmTerm`,
  `Papers.arxiv_2407_17692.FreeAddMagma.IsPmSubstitution`,
  `Papers.arxiv_2407_17692.FreeAddMagma.evalPmTerm`
- `Papers.arxiv_2407_17692.FreeAddMagma.IsTreeLabelization`,
  `Papers.arxiv_2407_17692.FreeAddMagma.treeLabelization`,
  `Papers.arxiv_2407_17692.FreeAddMagma.labelizationFamily`,
  `Papers.arxiv_2407_17692.FreeAddMagma.rootedTreeFamily`,
  `FreeAddMagma.rootedTreeFamily_eq_of_rootedTreeIso`

## Source correspondence

- `\label{AllTheFinitePrimeSets}`: `FreeAddMagma.revAdd`, `FreeAddMagma.pmAdd`,
  `FreeAddMagma.isAddPrimeSet_insert_pmAdd`.
- `\label{SmallPrimeSets}`: `FreeAddMagma.isAddPrimeSet_encard_zero_iff`,
  `FreeAddMagma.isAddPrimeSet_encard_one_iff`, `FreeAddMagma.isAddPrimeSet_encard_two_iff`,
  `FreeAddMagma.isAddPrimeSet_encard_three_iff`.
- `\label{Labelization}`: `FreeAddMagma.PmTerm`, `FreeAddMagma.IsPmSubstitution`,
  `FreeAddMagma.evalPmTerm`, `FreeAddMagma.IsTreeLabelization`, `FreeAddMagma.treeLabelization`,
  `FreeAddMagma.labelizationFamily`, `FreeAddMagma.rootedTreeFamily`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Pointwise Papers.arxiv_2407_17692.FreeAddMagma

namespace Papers.arxiv_2407_17692

/-! ### Part 1: Reversed and signed magma addition (`x - y = y + x` and `x ± y`) -/

namespace FreeAddMagma
open _root_.FreeAddMagma
section SignedAddition

/-- Reversed magma addition $x - y := y + x$ on `FreeAddMagma Unit`. -/
def revAdd (x y : FreeAddMagma Unit) : FreeAddMagma Unit := y + x
theorem revAdd_def (x y : FreeAddMagma Unit) : revAdd x y = y + x := rfl
@[simp, grind =] theorem revAdd_apply (x y : FreeAddMagma Unit) : revAdd x y = y + x := rfl

/-- Signed magma addition $x \pm y$ (`x + y` when `s = true`, `y + x` when `s = false`). -/
def pmAdd (s : Bool) (x y : FreeAddMagma Unit) : FreeAddMagma Unit := if s then x + y else y + x
theorem pmAdd_def (s : Bool) (x y : FreeAddMagma Unit) :
    pmAdd s x y = if s then x + y else y + x := rfl
@[simp, grind =] theorem pmAdd_true (x y : FreeAddMagma Unit) : pmAdd true x y = x + y := rfl
@[simp, grind =] theorem pmAdd_false (x y : FreeAddMagma Unit) : pmAdd false x y = y + x := rfl
/-- Every signed sum `pmAdd s x y` equals either `x + y` or `revAdd x y`. -/
theorem pmAdd_eq_add_or_revAdd (s : Bool) (x y : FreeAddMagma Unit) :
    pmAdd s x y = x + y ∨ pmAdd s x y = revAdd x y := by cases s <;> simp
/-- Left operand `x` is an immediate summand of `pmAdd s x y`. -/
theorem immChild_pmAdd_left (s : Bool) (x y : FreeAddMagma Unit) : ImmChild (pmAdd s x y) x := by
  cases s; exacts [immChild_add_right y x, immChild_add_left x y]
/-- Right operand `y` is an immediate summand of `pmAdd s x y`. -/
theorem immChild_pmAdd_right (s : Bool) (x y : FreeAddMagma Unit) : ImmChild (pmAdd s x y) y := by
  cases s; exacts [immChild_add_left y x, immChild_add_right x y]
/-- `z → x` in `FreeAddMagma Unit` iff `z = pmAdd s a x` for some `a` and `s`. -/
theorem immChild_iff_exists_pmAdd {z x : FreeAddMagma Unit} :
    ImmChild z x ↔ ∃ a s, z = pmAdd s a x := by
  rw [immChild_iff]; refine ⟨fun h ↦ ?_, fun ⟨a, s, h⟩ ↦ ?_⟩
  · rcases h with ⟨u, v, rfl, rfl | rfl⟩; exacts [⟨v, false, rfl⟩, ⟨u, true, rfl⟩]
  · subst h; cases s; exacts [⟨x, a, rfl, Or.inl rfl⟩, ⟨a, x, rfl, Or.inr rfl⟩]
/-- Strict subtree inequality `x < pmAdd s x y`. -/
theorem lt_pmAdd_left (s : Bool) (x y : FreeAddMagma Unit) : x < pmAdd s x y := by
  cases s; exacts [lt_add_right y x, lt_add_left x y]
/-- Strict subtree inequality `y < pmAdd s x y`. -/
theorem lt_pmAdd_right (s : Bool) (x y : FreeAddMagma Unit) : y < pmAdd s x y := by
  cases s; exacts [lt_add_left y x, lt_add_right x y]
@[simp] theorem pmAdd_ne_one (s : Bool) (x y : FreeAddMagma Unit) : pmAdd s x y ≠ 1 := by
  cases s <;> simp
@[simp] theorem one_ne_pmAdd (s : Bool) (x y : FreeAddMagma Unit) :
    (1 : FreeAddMagma Unit) ≠ pmAdd s x y := (pmAdd_ne_one s x y).symm
@[simp, grind =] theorem length_pmAdd (s : Bool) (x y : FreeAddMagma Unit) :
    (pmAdd s x y).length = x.length + y.length := by cases s <;> simp [Nat.add_comm]

/-- Adjoining `pmAdd s a x` for `x ∈ p` preserves `AddMagma.IsAddPrimeSet`. -/
theorem isAddPrimeSet_insert_pmAdd {p : Set (FreeAddMagma Unit)} (hp : AddMagma.IsAddPrimeSet p)
    {x : FreeAddMagma Unit} (hx : x ∈ p) (a : FreeAddMagma Unit) (s : Bool) :
    AddMagma.IsAddPrimeSet (insert (pmAdd s a x) p) := by
  rintro u v (hpm | huv)
  · cases s <;> obtain ⟨rfl, rfl⟩ := add_inj.mp hpm
    exacts [Or.inl (Set.mem_insert_of_mem _ hx), Or.inr (Set.mem_insert_of_mem _ hx)]
  · exact (hp huv).imp (Set.mem_insert_of_mem _) (Set.mem_insert_of_mem _)
/-- For any `a : FreeAddMagma Unit` and `s : Bool`, `{1, pmAdd s a 1}` is an additive prime set. -/
theorem isAddPrimeSet_pair_pmAdd (a : FreeAddMagma Unit) (s : Bool) :
    AddMagma.IsAddPrimeSet ({1, pmAdd s a 1} : Set (FreeAddMagma Unit)) := by
  rw [Set.pair_comm]; exact isAddPrimeSet_insert_pmAdd isAddPrimeSet_singleton_one rfl a s
/-- Every branching triple `{1, pmAdd s₁ a 1, pmAdd s₂ b 1}` is an additive prime set. -/
theorem isAddPrimeSet_pmAdd_branch_triple (a b : FreeAddMagma Unit) (s₁ s₂ : Bool) :
    AddMagma.IsAddPrimeSet ({1, pmAdd s₁ a 1, pmAdd s₂ b 1} : Set (FreeAddMagma Unit)) := by
  convert isAddPrimeSet_insert_pmAdd (isAddPrimeSet_pair_pmAdd a s₁) (Or.inl rfl) b s₂ using 1
  ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
/-- Every chain triple `{1, pmAdd s₁ a 1, pmAdd s₂ b (pmAdd s₁ a 1)}` is an additive prime set. -/
theorem isAddPrimeSet_pmAdd_chain_triple (a b : FreeAddMagma Unit) (s₁ s₂ : Bool) :
    AddMagma.IsAddPrimeSet ({1, pmAdd s₁ a 1, pmAdd s₂ b (pmAdd s₁ a 1)} : Set _) := by
  convert isAddPrimeSet_insert_pmAdd (isAddPrimeSet_pair_pmAdd a s₁) (Or.inr rfl) b s₂ using 1
  ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
/-- As `(s₁, s₂)` ranges over `Bool × Bool`, `{1, pmAdd s₁ a 1, pmAdd s₂ b (pmAdd s₁ a 1)}` sweeps
out `{1, a + 1, b + (a + 1)}`, `{1, 1 + a, b + (1 + a)}`, `{1, a + 1, (a + 1) + b}`, and
`{1, 1 + a, (1 + a) + b}`. -/
theorem range_pmAdd_chain_triple (a b : FreeAddMagma Unit) :
    Set.range (fun s : Bool × Bool ↦
      ({1, pmAdd s.1 a 1, pmAdd s.2 b (pmAdd s.1 a 1)} : Set (FreeAddMagma Unit))) =
      {{1, a + 1, b + (a + 1)}, {1, 1 + a, b + (1 + a)},
       {1, a + 1, (a + 1) + b}, {1, 1 + a, (1 + a) + b}} := by
  ext S; simp only [Set.mem_range, Prod.exists, Bool.exists_bool, pmAdd_false, pmAdd_true,
    Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

end SignedAddition

/-! ### Part 2: Small additive prime sets ($|\mathfrak{p}| \le 3$) -/

section SmallPrimeSets

/-- A subset `p ⊆ FreeAddMagma Unit` is an additive prime set with `p.encard = 0` iff `p = ∅`. -/
theorem isAddPrimeSet_encard_zero_iff {p : Set (FreeAddMagma Unit)} :
    AddMagma.IsAddPrimeSet p ∧ p.encard = 0 ↔ p = ∅ :=
  ⟨fun ⟨_, hc⟩ ↦ Set.encard_eq_zero.mp hc,
    fun h ↦ h ▸ ⟨AddMagma.isAddPrimeSet_empty, Set.encard_empty⟩⟩
/-- A subset `p ⊆ FreeAddMagma Unit` is finite and prime with `p.ncard = 0` iff `p = ∅`. -/
theorem isAddPrimeSet_finite_ncard_zero_iff {p : Set (FreeAddMagma Unit)} :
    AddMagma.IsAddPrimeSet p ∧ p.Finite ∧ p.ncard = 0 ↔ p = ∅ :=
  ⟨fun ⟨_, hfin, hc⟩ ↦ (Set.ncard_eq_zero hfin).mp hc, fun h ↦ h ▸
    ⟨AddMagma.isAddPrimeSet_empty, Set.finite_empty, Set.ncard_empty (FreeAddMagma Unit)⟩⟩
/-- A subset `p ⊆ FreeAddMagma Unit` is an additive prime set with `p.encard = 1` iff `p = {1}`. -/
theorem isAddPrimeSet_encard_one_iff {p : Set (FreeAddMagma Unit)} :
    AddMagma.IsAddPrimeSet p ∧ p.encard = 1 ↔ p = {1} := by
  refine ⟨fun ⟨hp, hc⟩ ↦ ?_, fun h ↦ h ▸ ⟨isAddPrimeSet_singleton_one, Set.encard_singleton 1⟩⟩
  obtain ⟨x, rfl⟩ := Set.encard_eq_one.mp hc
  rw [Set.mem_singleton_iff.mp (one_mem_of_isAddPrimeSet hp ⟨x, rfl⟩)]
/-- Every finite additive prime set `p ⊆ FreeAddMagma Unit` with `p.ncard = 1` equals `{1}`. -/
theorem eq_singleton_one_of_isAddPrimeSet_of_ncard_eq_one {p : Set (FreeAddMagma Unit)}
    (hp : AddMagma.IsAddPrimeSet p) (hfin : p.Finite) (hc : p.ncard = 1) : p = {1} :=
  isAddPrimeSet_encard_one_iff.mp ⟨hp, by rw [← hfin.cast_ncard_eq, hc, Nat.cast_one]⟩

/-- Every additive prime set `p` with `p.encard = 2` equals `{1, pmAdd s a 1}` for some `a, s`. -/
theorem eq_pair_pmAdd_of_isAddPrimeSet_of_encard_eq_two {p : Set (FreeAddMagma Unit)}
    (hp : AddMagma.IsAddPrimeSet p) (hc : p.encard = 2) :
    ∃ a : FreeAddMagma Unit, ∃ s : Bool, p = {1, pmAdd s a 1} := by
  obtain ⟨u, v, huv, rfl⟩ := Set.encard_eq_two.mp hc
  have hex : ∃ x : FreeAddMagma Unit, x ≠ 1 ∧ ({u, v} : Set (FreeAddMagma Unit)) = {1, x} := by
    rcases one_mem_of_isAddPrimeSet hp ⟨u, Or.inl rfl⟩ with rfl | rfl
    exacts [⟨v, huv.symm, rfl⟩, ⟨u, huv, Set.pair_comm u 1⟩]
  obtain ⟨x, hx1, hpair⟩ := hex
  rcases eq_one_or_exists_add x with rfl | ⟨y, z, rfl⟩
  · exact (hx1 rfl).elim
  · rcases (hpair ▸ hp) (Or.inr rfl : y + z ∈ ({1, y + z} : Set _)) with
      (rfl | hyx) | (rfl | hzx)
    exacts [⟨z, false, hpair⟩, ((lt_add_left y z).ne hyx).elim,
      ⟨y, true, hpair⟩, ((lt_add_right y z).ne hzx).elim]
/-- Every pair `{1, pmAdd s a 1}` is an additive prime set of extended cardinality `2`. -/
theorem isAddPrimeSet_and_encard_eq_two_pair_pmAdd (a : FreeAddMagma Unit) (s : Bool) :
    AddMagma.IsAddPrimeSet ({1, pmAdd s a 1} : Set (FreeAddMagma Unit)) ∧
      ({1, pmAdd s a 1} : Set (FreeAddMagma Unit)).encard = 2 :=
  ⟨isAddPrimeSet_pair_pmAdd a s, Set.encard_pair (one_ne_pmAdd s a 1)⟩
/-- Characterization of additive prime sets of extended cardinality `2` in `FreeAddMagma Unit`. -/
theorem isAddPrimeSet_encard_two_iff {p : Set (FreeAddMagma Unit)} :
    AddMagma.IsAddPrimeSet p ∧ p.encard = 2 ↔
      ∃ a : FreeAddMagma Unit, ∃ s : Bool, p = {1, pmAdd s a 1} :=
  ⟨fun ⟨hp, hc⟩ ↦ eq_pair_pmAdd_of_isAddPrimeSet_of_encard_eq_two hp hc,
    fun ⟨a, s, h⟩ ↦ h ▸ isAddPrimeSet_and_encard_eq_two_pair_pmAdd a s⟩
/-- Every finite additive prime set `p` with `p.ncard = 2` has the form `{1, pmAdd s a 1}`. -/
theorem eq_pair_pmAdd_of_isAddPrimeSet_of_ncard_eq_two {p : Set (FreeAddMagma Unit)}
    (hp : AddMagma.IsAddPrimeSet p) (hfin : p.Finite) (hc : p.ncard = 2) :
    ∃ a : FreeAddMagma Unit, ∃ s : Bool, p = {1, pmAdd s a 1} :=
  eq_pair_pmAdd_of_isAddPrimeSet_of_encard_eq_two hp (by rw [← hfin.cast_ncard_eq, hc]; rfl)

/-- Every additive prime set `p` with `p.encard = 3` has branching form `{1, pmAdd s₁ a 1,
pmAdd s₂ b 1}` or chain form `{1, pmAdd s₁ a 1, pmAdd s₂ b (pmAdd s₁ a 1)}`. -/
theorem eq_triple_pmAdd_of_isAddPrimeSet_of_encard_eq_three {p : Set (FreeAddMagma Unit)}
    (hp : AddMagma.IsAddPrimeSet p) (hc : p.encard = 3) :
    (∃ a b : FreeAddMagma Unit, ∃ s₁ s₂ : Bool, p = {1, pmAdd s₁ a 1, pmAdd s₂ b 1}) ∨
      (∃ a b : FreeAddMagma Unit, ∃ s₁ s₂ : Bool,
        p = {1, pmAdd s₁ a 1, pmAdd s₂ b (pmAdd s₁ a 1)}) := by
  have hfin : p.Finite := Set.encard_ne_top_iff.mp (hc ▸ ENat.natCast_ne_top 3)
  have hncard : p.ncard = 3 := Nat.cast_inj.mp (hfin.cast_ncard_eq.trans hc)
  obtain ⟨x, hx⟩ := hfin.exists_maximal (Set.nonempty_of_ncard_ne_zero (by omega))
  have hp' := isAddPrimeSet_diff_singleton_of_maximal hp hx
  have hncard' : (p \ {x}).ncard = 2 := by rw [Set.ncard_sdiff_singleton_of_mem hx.1, hncard]
  obtain ⟨a, s₁, hdiff⟩ := eq_pair_pmAdd_of_isAddPrimeSet_of_ncard_eq_two hp' hfin.sdiff hncard'
  have hx1 : x ≠ 1 := fun hxeq ↦
    ((hdiff ▸ Or.inl rfl : (1 : FreeAddMagma Unit) ∈ p \ {x}).2 hxeq.symm)
  rcases eq_one_or_exists_add x with rfl | ⟨y, z, rfl⟩
  · exact (hx1 rfl).elim
  · have hchild : ∃ w ∈ p \ {y + z}, ImmChild (y + z) w := (hp hx.1).elim
      (fun hy ↦ ⟨y, ⟨hy, (lt_add_left y z).ne⟩, immChild_add_left y z⟩)
      (fun hz ↦ ⟨z, ⟨hz, (lt_add_right y z).ne⟩, immChild_add_right y z⟩)
    obtain ⟨w, hw_mem, hw_imm⟩ := hchild
    obtain ⟨b, s₂, hbw⟩ := immChild_iff_exists_pmAdd.mp hw_imm
    have hp_eq : p = {1, pmAdd s₁ a 1, y + z} := by
      have hins : p = insert (y + z) (p \ {y + z}) := by
        ext u; simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
        exact ⟨fun h ↦ if he : u = y + z then Or.inl he else Or.inr ⟨h, he⟩,
          by rintro (rfl | ⟨h, -⟩); exacts [hx.1, h]⟩
      rw [hins, hdiff]; ext u; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hdiff] at hw_mem; rcases hw_mem with rfl | rfl
    exacts [Or.inl ⟨a, b, s₁, s₂, by rw [hp_eq, hbw]⟩,
      Or.inr ⟨a, b, s₁, s₂, by rw [hp_eq, hbw]⟩]
/-- Finite `ncard = 3` specialization classifying additive prime sets of size `3`. -/
theorem eq_triple_pmAdd_of_isAddPrimeSet_of_ncard_eq_three {p : Set (FreeAddMagma Unit)}
    (hp : AddMagma.IsAddPrimeSet p) (hfin : p.Finite) (hc : p.ncard = 3) :
    (∃ a b : FreeAddMagma Unit, ∃ s₁ s₂ : Bool, p = {1, pmAdd s₁ a 1, pmAdd s₂ b 1}) ∨
      (∃ a b : FreeAddMagma Unit, ∃ s₁ s₂ : Bool,
        p = {1, pmAdd s₁ a 1, pmAdd s₂ b (pmAdd s₁ a 1)}) :=
  eq_triple_pmAdd_of_isAddPrimeSet_of_encard_eq_three hp (by rw [← hfin.cast_ncard_eq, hc]; rfl)
/-- Exact characterization of additive prime sets of extended cardinality `3`. -/
theorem isAddPrimeSet_encard_three_iff {p : Set (FreeAddMagma Unit)} :
    AddMagma.IsAddPrimeSet p ∧ p.encard = 3 ↔
      (∃ a b : FreeAddMagma Unit, ∃ s₁ s₂ : Bool,
        pmAdd s₁ a 1 ≠ pmAdd s₂ b 1 ∧ p = {1, pmAdd s₁ a 1, pmAdd s₂ b 1}) ∨
      (∃ a b : FreeAddMagma Unit, ∃ s₁ s₂ : Bool,
        p = {1, pmAdd s₁ a 1, pmAdd s₂ b (pmAdd s₁ a 1)}) := by
  refine ⟨fun ⟨hp, hc⟩ ↦ ?_, ?_⟩
  · rcases eq_triple_pmAdd_of_isAddPrimeSet_of_encard_eq_three hp hc with
      ⟨a, b, s₁, s₂, rfl⟩ | hchain
    · refine Or.inl ⟨a, b, s₁, s₂, fun heq ↦ ?_, rfl⟩
      rw [heq, Set.pair_eq_singleton, Set.encard_pair (one_ne_pmAdd s₂ b 1)] at hc
      exact absurd hc (by decide)
    · exact Or.inr hchain
  · rintro (⟨a, b, s₁, s₂, hne, rfl⟩ | ⟨a, b, s₁, s₂, rfl⟩)
    · exact ⟨isAddPrimeSet_pmAdd_branch_triple a b s₁ s₂, by
        rw [Set.encard_insert_of_notMem (by simp), Set.encard_pair hne]; rfl⟩
    · refine ⟨isAddPrimeSet_pmAdd_chain_triple a b s₁ s₂, ?_⟩
      rw [Set.encard_insert_of_notMem (by simp [one_ne_pmAdd s₂ b (pmAdd s₁ a 1)]),
        Set.encard_pair (lt_pmAdd_right s₂ b (pmAdd s₁ a 1)).ne]; rfl

end SmallPrimeSets

/-! ### Part 3: Formal $\pm$-terms $\mathscr{L}$ and substitutions -/

section PmTermsAndSubstitutions

/-- Alphabet $\Sigma = \{1\} \cup \{x_n \mid n \in \mathbb{N}\} \cup \{(, ), \pm\}$. -/
inductive PmSymbol : Type
  /-- Constant symbol `1`. -/ | one : PmSymbol
  /-- Indexed variable symbol $x_n$. -/ | var : ℕ → PmSymbol
  /-- Opening parenthesis `(`. -/ | lparen : PmSymbol
  /-- Closing parenthesis `)`. -/ | rparen : PmSymbol
  /-- Binary operator symbol `±`. -/ | pmSym : PmSymbol
  deriving DecidableEq

/-- Formal $\pm$-terms $\mathscr{L}$ generated by `1`, variables `var n`, and `(x ± y)`. -/
inductive PmTerm : Type
  /-- Constant term `1`. -/ | one : PmTerm
  /-- Variable term `var n`. -/ | var : ℕ → PmTerm
  /-- Binary $\pm$-term `(x ± y)`. -/ | pm : PmTerm → PmTerm → PmTerm
  deriving DecidableEq

/-- Serialization of `t : PmTerm` as a parenthesized word in `List PmSymbol` ($\Sigma^*$). -/
def PmTerm.toSymbols : PmTerm → List PmSymbol
  | .one => [.one] | .var n => [.var n]
  | .pm x y => [.lparen] ++ x.toSymbols ++ [.pmSym] ++ y.toSymbols ++ [.rparen]
@[simp] theorem PmTerm.toSymbols_one : PmTerm.one.toSymbols = [.one] := rfl
@[simp] theorem PmTerm.toSymbols_var (n : ℕ) : (PmTerm.var n).toSymbols = [.var n] := rfl
@[simp] theorem PmTerm.toSymbols_pm (x y : PmTerm) : (PmTerm.pm x y).toSymbols =
    [.lparen] ++ x.toSymbols ++ [.pmSym] ++ y.toSymbols ++ [.rparen] := rfl

private def PmTerm.nodeCount : PmTerm → ℕ
  | .one => 1 | .var _ => 1 | .pm x y => x.nodeCount + y.nodeCount + 1
private def parsePmSymbols : ℕ → List PmSymbol → Option (PmTerm × List PmSymbol)
  | 0, _ => none | _ + 1, .one :: rest => some (.one, rest)
  | _ + 1, .var n :: rest => some (.var n, rest)
  | fuel + 1, .lparen :: s => match parsePmSymbols fuel s with
      | some (x, .pmSym :: s₂) => match parsePmSymbols fuel s₂ with
          | some (y, .rparen :: rest) => some (.pm x y, rest) | _ => none
      | _ => none
  | _ + 1, _ => none

private theorem parsePmSymbols_toSymbols_append (t : PmTerm) :
    ∀ (fuel : ℕ) (rest : List PmSymbol), t.nodeCount ≤ fuel →
      parsePmSymbols fuel (t.toSymbols ++ rest) = some (t, rest) := by
  induction t with
  | one =>
    intro fuel _ hf; cases fuel with | zero => simp [PmTerm.nodeCount] at hf | succ => rfl
  | var _ =>
    intro fuel _ hf; cases fuel with | zero => simp [PmTerm.nodeCount] at hf | succ => rfl
  | pm x y ihx ihy =>
    intro fuel rest hfuel; cases fuel with
    | zero => simp [PmTerm.nodeCount] at hfuel
    | succ k =>
      have hx : x.nodeCount ≤ k := by simp [PmTerm.nodeCount] at hfuel; omega
      have hy : y.nodeCount ≤ k := by simp [PmTerm.nodeCount] at hfuel; omega
      have hlist : (PmTerm.pm x y).toSymbols ++ rest =
          .lparen :: (x.toSymbols ++ (.pmSym :: (y.toSymbols ++ (.rparen :: rest)))) := by
        simp [List.append_assoc]
      rw [hlist]; simp only [parsePmSymbols, ihx k _ hx, ihy k _ hy]

/-- `PmTerm.toSymbols` is injective, embedding `PmTerm` faithfully into `List PmSymbol`. -/
theorem PmTerm.toSymbols_injective : Function.Injective PmTerm.toSymbols := by
  intro t₁ t₂ heq; let fuel := max t₁.nodeCount t₂.nodeCount
  have h₁ := parsePmSymbols_toSymbols_append t₁ fuel [] (le_max_left _ _)
  have h₂ := parsePmSymbols_toSymbols_append t₂ fuel [] (le_max_right _ _)
  rw [List.append_nil] at h₁ h₂; rw [heq] at h₁
  exact (Prod.mk.inj (Option.some.inj (h₁.symm.trans h₂))).1

/-- A mapping `σ : PmTerm → FreeAddMagma Unit` is a $\pm$-substitution if `σ .one = 1` and
`σ (.pm x y) = σ x + σ y ∨ σ (.pm x y) = σ y + σ x` for all `x, y : PmTerm`. -/
def IsPmSubstitution (σ : PmTerm → FreeAddMagma Unit) : Prop :=
  σ .one = 1 ∧ ∀ x y : PmTerm, σ (.pm x y) = σ x + σ y ∨ σ (.pm x y) = σ y + σ x
theorem isPmSubstitution_def (σ : PmTerm → FreeAddMagma Unit) : IsPmSubstitution σ =
    (σ .one = 1 ∧ ∀ x y : PmTerm, σ (.pm x y) = σ x + σ y ∨ σ (.pm x y) = σ y + σ x) := rfl
@[simp, grind =] theorem isPmSubstitution_iff {σ : PmTerm → FreeAddMagma Unit} :
    IsPmSubstitution σ ↔
      σ .one = 1 ∧ ∀ x y : PmTerm, σ (.pm x y) = σ x + σ y ∨ σ (.pm x y) = σ y + σ x := Iff.rfl

/-- Constructive evaluation of `PmTerm` from a variable valuation `val` and sign choice `sign`. -/
def evalPmTerm (val : ℕ → FreeAddMagma Unit) (sign : PmTerm → PmTerm → Bool) :
    PmTerm → FreeAddMagma Unit
  | .one => 1 | .var n => val n
  | .pm x y => pmAdd (sign x y) (evalPmTerm val sign x) (evalPmTerm val sign y)
theorem evalPmTerm_def (val : ℕ → FreeAddMagma Unit) (sign : PmTerm → PmTerm → Bool) (t : PmTerm) :
    evalPmTerm val sign t = PmTerm.rec 1 val (fun x y vx vy ↦ pmAdd (sign x y) vx vy) t := by
  induction t with
  | one => rfl | var _ => rfl | pm x y ihx ihy => dsimp only [evalPmTerm]; rw [ihx, ihy]
@[simp, grind =] theorem evalPmTerm_one (val : ℕ → FreeAddMagma Unit)
    (sign : PmTerm → PmTerm → Bool) : evalPmTerm val sign .one = 1 := rfl
@[simp, grind =] theorem evalPmTerm_var (val : ℕ → FreeAddMagma Unit)
    (sign : PmTerm → PmTerm → Bool) (n : ℕ) : evalPmTerm val sign (.var n) = val n := rfl
@[simp, grind =] theorem evalPmTerm_pm (val : ℕ → FreeAddMagma Unit)
    (sign : PmTerm → PmTerm → Bool) (x y : PmTerm) : evalPmTerm val sign (.pm x y) =
      pmAdd (sign x y) (evalPmTerm val sign x) (evalPmTerm val sign y) := rfl
/-- Every evaluator `evalPmTerm val sign` is a $\pm$-substitution. -/
theorem isPmSubstitution_evalPmTerm (val : ℕ → FreeAddMagma Unit)
    (sign : PmTerm → PmTerm → Bool) : IsPmSubstitution (evalPmTerm val sign) :=
  ⟨rfl, fun x y ↦ by cases h : sign x y <;> simp [h]⟩
/-- `IsPmSubstitution σ` holds iff `σ = evalPmTerm val sign` for some `val` and `sign`. -/
theorem isPmSubstitution_iff_exists_evalPmTerm {σ : PmTerm → FreeAddMagma Unit} :
    IsPmSubstitution σ ↔ ∃ val sign, σ = evalPmTerm val sign := by
  refine ⟨fun hσ ↦ ?_, fun ⟨val, sign, h⟩ ↦ h ▸ isPmSubstitution_evalPmTerm val sign⟩; classical
  let sign : PmTerm → PmTerm → Bool := fun x y ↦ decide (σ (.pm x y) = σ x + σ y)
  refine ⟨fun n ↦ σ (.var n), sign, funext fun t ↦ ?_⟩; induction t with
  | one => exact hσ.1 | var _ => rfl
  | pm x y ihx ihy =>
    simp only [evalPmTerm_pm, ← ihx, ← ihy]; by_cases hp : σ (.pm x y) = σ x + σ y
    · rw [show sign x y = true from decide_eq_true hp, pmAdd_true, hp]
    · rw [show sign x y = false from decide_eq_false hp, pmAdd_false, (hσ.2 x y).resolve_left hp]
/-- Every $\pm$-substitution `σ` preserves the sign choice on repeated `.pm (.var 0) .one`. -/
theorem image_pmSubstitution_chain_triple {σ : PmTerm → FreeAddMagma Unit}
    (hσ : IsPmSubstitution σ) : ∃ s₁ s₂ : Bool,
      σ '' ({.one, .pm (.var 0) .one, .pm (.var 1) (.pm (.var 0) .one)} : Set PmTerm) =
        {1, pmAdd s₁ (σ (.var 0)) 1, pmAdd s₂ (σ (.var 1)) (pmAdd s₁ (σ (.var 0)) 1)} := by
  obtain ⟨val, sign, rfl⟩ := isPmSubstitution_iff_exists_evalPmTerm.mp hσ
  refine ⟨sign (.var 0) .one, sign (.var 1) (.pm (.var 0) .one), ?_⟩; ext z; simp
/-- Worked substitution mapping `var 0 ↦ two`, `var 1 ↦ rightComb 3` with `-` on `a ± 1` and `+`
on `b ± (a ± 1)` yields `{1, revAdd two 1, rightComb 3 + revAdd two 1}`. -/
theorem evalPmTerm_worked_example :
    let val : ℕ → FreeAddMagma Unit := fun n ↦ if n = 0 then two else rightComb 3
    let sign : PmTerm → PmTerm → Bool := fun x _ ↦ if x = .var 0 then false else true
    evalPmTerm val sign ''
        ({.one, .pm (.var 0) .one, .pm (.var 1) (.pm (.var 0) .one)} : Set PmTerm) =
      {1, revAdd two 1, rightComb 3 + revAdd two 1} := by ext z; simp

end PmTermsAndSubstitutions

/-! ### Part 4: Rooted tree labelizations and prime-set families $\Lambda(T)$ -/

section TreeLabelizationsAndFamilies
variable {V : Type*} {T : SimpleGraph V}

/-- A labelization of `(T, r)` sends `r ↦ .one` and each `y ≠ r` to
`.pm (.var (varOf ⟨y, hy⟩)) (Lab (hT.treeParent r y))` with `varOf` injective. -/
def IsTreeLabelization (hT : T.IsTree) (r : V) (Lab : V → PmTerm) : Prop :=
  ∃ varOf : {y : V // y ≠ r} → ℕ, Function.Injective varOf ∧ Lab r = .one ∧
    ∀ (y : V) (hy : y ≠ r), Lab y = .pm (.var (varOf ⟨y, hy⟩)) (Lab (hT.treeParent r y))
theorem isTreeLabelization_def (hT : T.IsTree) (r : V) (Lab : V → PmTerm) :
    IsTreeLabelization hT r Lab = (∃ varOf : {y : V // y ≠ r} → ℕ, Function.Injective varOf ∧
      Lab r = .one ∧ ∀ (y : V) (hy : y ≠ r),
        Lab y = .pm (.var (varOf ⟨y, hy⟩)) (Lab (hT.treeParent r y))) := rfl
@[simp, grind =] theorem isTreeLabelization_iff {hT : T.IsTree} {r : V} {Lab : V → PmTerm} :
    IsTreeLabelization hT r Lab ↔ ∃ varOf : {y : V // y ≠ r} → ℕ, Function.Injective varOf ∧
      Lab r = .one ∧ ∀ (y : V) (hy : y ≠ r),
        Lab y = .pm (.var (varOf ⟨y, hy⟩)) (Lab (hT.treeParent r y)) := Iff.rfl
/-- Edge-step characterization of `IsTreeLabelization` along `hT.IsChild r x y`. -/
theorem isTreeLabelization_iff_isChild {hT : T.IsTree} {r : V} {Lab : V → PmTerm} :
    IsTreeLabelization hT r Lab ↔ ∃ varOf : {y : V // y ≠ r} → ℕ, Function.Injective varOf ∧
      Lab r = .one ∧ ∀ ⦃x y : V⦄ (hxy : hT.IsChild r x y),
        Lab y = .pm (.var (varOf ⟨y, hxy.ne_root⟩)) (Lab x) := by
  rw [isTreeLabelization_iff]
  refine exists_congr fun varOf ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun hstep x y hxy ↦ by rw [hstep y hxy.ne_root, hT.isAncestor_treeParent_of_isChild hxy],
      fun hchild y hy ↦ hchild (hT.isChild_treeParent hy)⟩
/-- Every rooted tree labelization maps the root `r` to `.one`. -/
theorem IsTreeLabelization.map_root {hT : T.IsTree} {r : V} {Lab : V → PmTerm}
    (hLab : IsTreeLabelization hT r Lab) : Lab r = .one := let ⟨_, _, hroot, _⟩ := hLab; hroot
/-- Along `hT.IsChild r x y`, `Lab y = .pm (.var k) (Lab x)` for some `k : ℕ`. -/
theorem IsTreeLabelization.exists_var_of_isChild {hT : T.IsTree} {r : V} {Lab : V → PmTerm}
    (hLab : IsTreeLabelization hT r Lab) {x y : V} (hxy : hT.IsChild r x y) :
    ∃ k : ℕ, Lab y = .pm (.var k) (Lab x) :=
  let ⟨varOf, _, _, hchild⟩ := isTreeLabelization_iff_isChild.mp hLab
  ⟨varOf ⟨y, hxy.ne_root⟩, hchild hxy⟩
/-- Every rooted tree labelization `Lab : V → PmTerm` is injective. -/
theorem IsTreeLabelization.injective {hT : T.IsTree} {r : V} {Lab : V → PmTerm}
    (hLab : IsTreeLabelization hT r Lab) : Function.Injective Lab := by
  obtain ⟨varOf, hinj, hroot, hstep⟩ := hLab
  intro u v huv; by_cases hu : u = r <;> by_cases hv : v = r
  · exact hu.trans hv.symm
  · subst hu; rw [hroot, hstep v hv] at huv; cases huv
  · subst hv; rw [hstep u hu, hroot] at huv; cases huv
  · rw [hstep u hu, hstep v hv] at huv
    injection huv with hvar _; injection hvar with hidx; exact congrArg Subtype.val (hinj hidx)

/-- Constructive rooted tree labelization built by recursion on `T.vertexLength r v`. -/
noncomputable def treeLabelization (hT : T.IsTree) (r : V) (ι : V → ℕ) (v : V) : PmTerm :=
  Nat.rec (motive := fun _ ↦ V → PmTerm) (fun _ ↦ .one)
    (fun _ ih w ↦ .pm (.var (ι w)) (ih (hT.treeParent r w))) (T.vertexLength r v) v
theorem treeLabelization_def (hT : T.IsTree) (r : V) (ι : V → ℕ) (v : V) :
    treeLabelization hT r ι v = Nat.rec (motive := fun _ ↦ V → PmTerm) (fun _ ↦ .one)
      (fun _ ih w ↦ .pm (.var (ι w)) (ih (hT.treeParent r w))) (T.vertexLength r v) v := rfl
@[simp, grind =] theorem treeLabelization_root (hT : T.IsTree) (r : V) (ι : V → ℕ) :
    treeLabelization hT r ι r = .one := by
  rw [treeLabelization_def, SimpleGraph.vertexLength_self]; rfl
/-- Step equation of `treeLabelization` at any non-root vertex `y ≠ r`. -/
theorem treeLabelization_of_ne_root (hT : T.IsTree) (r : V) (ι : V → ℕ) {y : V} (hy : y ≠ r) :
    treeLabelization hT r ι y = .pm (.var (ι y)) (treeLabelization hT r ι (hT.treeParent r y)) := by
  rw [treeLabelization_def, (hT.vertexLength_treeParent_add_one hy).symm]; rfl
/-- Step equation of `treeLabelization` along a child edge `hT.IsChild r x y`. -/
theorem treeLabelization_of_isChild (hT : T.IsTree) (r : V) (ι : V → ℕ) {x y : V}
    (hxy : hT.IsChild r x y) :
    treeLabelization hT r ι y = .pm (.var (ι y)) (treeLabelization hT r ι x) := by
  rw [treeLabelization_of_ne_root hT r ι hxy.ne_root, hT.isAncestor_treeParent_of_isChild hxy]
/-- Whenever `ι : V → ℕ` is injective, `treeLabelization hT r ι` is a rooted tree labelization. -/
theorem isTreeLabelization_treeLabelization (hT : T.IsTree) (r : V) {ι : V → ℕ}
    (hinj : Function.Injective ι) : IsTreeLabelization hT r (treeLabelization hT r ι) :=
  ⟨fun y ↦ ι y.1, hinj.comp Subtype.val_injective, treeLabelization_root hT r ι,
    fun _ hy ↦ treeLabelization_of_ne_root hT r ι hy⟩
/-- Every countable rooted tree `(T, r)` admits a labelization `Lab : V → PmTerm`. -/
theorem exists_isTreeLabelization [Countable V] (hT : T.IsTree) (r : V) :
    ∃ Lab : V → PmTerm, IsTreeLabelization hT r Lab :=
  let ⟨ι, hinj⟩ := exists_injective_nat V
  ⟨treeLabelization hT r ι, isTreeLabelization_treeLabelization hT r hinj⟩

/-- Family $\Lambda_{\mathrm{Lab}}(T)$ of substitution images associated to `Lab : V → PmTerm`. -/
def labelizationFamily (Lab : V → PmTerm) : Set (Set (FreeAddMagma Unit)) :=
  {p | ∃ σ : PmTerm → FreeAddMagma Unit, IsPmSubstitution σ ∧ p = Set.range (σ ∘ Lab)}
theorem labelizationFamily_def (Lab : V → PmTerm) : labelizationFamily Lab =
    {p | ∃ σ : PmTerm → FreeAddMagma Unit, IsPmSubstitution σ ∧ p = Set.range (σ ∘ Lab)} := rfl
@[simp, grind =] theorem mem_labelizationFamily_iff {Lab : V → PmTerm}
    {p : Set (FreeAddMagma Unit)} : p ∈ labelizationFamily Lab ↔
      ∃ σ : PmTerm → FreeAddMagma Unit, IsPmSubstitution σ ∧ p = Set.range (σ ∘ Lab) := Iff.rfl

/-- Intrinsic prime-set family $\Lambda(T)$ of `(T, r)`: ranges of maps `φ : V → FreeAddMagma Unit`
sending `r ↦ 1` and each child `y` of `x` to `pmAdd s a (φ x)`. -/
def rootedTreeFamily (hT : T.IsTree) (r : V) : Set (Set (FreeAddMagma Unit)) :=
  {p | ∃ φ : V → FreeAddMagma Unit, φ r = 1 ∧
    (∀ ⦃x y : V⦄, hT.IsChild r x y → ∃ a : FreeAddMagma Unit, ∃ s : Bool, φ y = pmAdd s a (φ x)) ∧
    p = Set.range φ}
theorem rootedTreeFamily_def (hT : T.IsTree) (r : V) : rootedTreeFamily hT r =
    {p | ∃ φ : V → FreeAddMagma Unit, φ r = 1 ∧
      (∀ ⦃x y : V⦄, hT.IsChild r x y → ∃ a s, φ y = pmAdd s a (φ x)) ∧ p = Set.range φ} := rfl
@[simp, grind =] theorem mem_rootedTreeFamily_iff {hT : T.IsTree} {r : V}
    {p : Set (FreeAddMagma Unit)} : p ∈ rootedTreeFamily hT r ↔
      ∃ φ : V → FreeAddMagma Unit, φ r = 1 ∧
        (∀ ⦃x y : V⦄, hT.IsChild r x y → ∃ a s, φ y = pmAdd s a (φ x)) ∧ p = Set.range φ := Iff.rfl

/-- Labelization independence: for any labelization `Lab` of `(T, r)`,
`labelizationFamily Lab = rootedTreeFamily hT r`. -/
theorem IsTreeLabelization.labelizationFamily_eq_rootedTreeFamily {hT : T.IsTree} {r : V}
    {Lab : V → PmTerm} (hLab : IsTreeLabelization hT r Lab) :
    labelizationFamily Lab = rootedTreeFamily hT r := by
  obtain ⟨varOf, hvarInj, hroot, hstep⟩ := hLab
  ext p; simp only [mem_labelizationFamily_iff, mem_rootedTreeFamily_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨σ, hσ, rfl⟩
    refine ⟨σ ∘ Lab, by simp [Function.comp_apply, hroot, hσ.1], fun x y hxy ↦ ?_, rfl⟩
    have hy : y ≠ r := hxy.ne_root
    have hly : Lab y = .pm (.var (varOf ⟨y, hy⟩)) (Lab x) := by
      rw [hstep y hy, hT.isAncestor_treeParent_of_isChild hxy]
    simp only [Function.comp_apply, hly]
    exact (hσ.2 (.var (varOf ⟨y, hy⟩)) (Lab x)).elim
      (fun hp ↦ ⟨σ (.var (varOf ⟨y, hy⟩)), true, hp⟩)
      (fun hm ↦ ⟨σ (.var (varOf ⟨y, hy⟩)), false, hm⟩)
  · rintro ⟨φ, hφr, hφc, rfl⟩; classical
    have hex : ∀ y : {y : V // y ≠ r},
        ∃ q : FreeAddMagma Unit × Bool, φ y.1 = pmAdd q.2 q.1 (φ (hT.treeParent r y.1)) :=
      fun y ↦ let ⟨a, s, h⟩ := hφc (hT.isChild_treeParent y.2); ⟨(a, s), h⟩
    let ch : {y : V // y ≠ r} → FreeAddMagma Unit × Bool := fun y ↦ Classical.choose (hex y)
    have hch : ∀ y, φ y.1 = pmAdd (ch y).2 (ch y).1 (φ (hT.treeParent r y.1)) :=
      fun y ↦ Classical.choose_spec (hex y)
    let val : ℕ → FreeAddMagma Unit := fun k ↦
      if hk : ∃ y, varOf y = k then (ch (Classical.choose hk)).1 else 1
    let sign : PmTerm → PmTerm → Bool := fun t₁ _ ↦ match t₁ with
      | .var k => if hk : ∃ y, varOf y = k then (ch (Classical.choose hk)).2 else true
      | _ => true
    have hval : ∀ y, val (varOf y) = (ch y).1 := fun y ↦ by
      have hk : ∃ z, varOf z = varOf y := ⟨y, rfl⟩
      simp only [val, hk, ↓reduceDIte, hvarInj (Classical.choose_spec hk)]
    have hsign : ∀ y (t₂ : PmTerm), sign (.var (varOf y)) t₂ = (ch y).2 := fun y _ ↦ by
      have hk : ∃ z, varOf z = varOf y := ⟨y, rfl⟩
      simp only [sign, hk, ↓reduceDIte, hvarInj (Classical.choose_spec hk)]
    have heval : ∀ (n : ℕ) (v : V), T.vertexLength r v = n →
        evalPmTerm val sign (Lab v) = φ v := by
      intro n; induction n with
      | zero => intro v hv; rw [hT.vertexLength_eq_zero_iff.mp hv, hroot, evalPmTerm_one, hφr]
      | succ m ih =>
        intro v hv
        have hv_ne : v ≠ r := by rintro rfl; rw [SimpleGraph.vertexLength_self] at hv; omega
        have hlen_par : T.vertexLength r (hT.treeParent r v) = m := by
          have := hT.vertexLength_treeParent_add_one hv_ne; omega
        rw [hstep v hv_ne, evalPmTerm_pm, evalPmTerm_var,
          hsign ⟨v, hv_ne⟩ (Lab (hT.treeParent r v)), hval ⟨v, hv_ne⟩,
          ih (hT.treeParent r v) hlen_par, ← hch ⟨v, hv_ne⟩]
    refine ⟨evalPmTerm val sign, isPmSubstitution_evalPmTerm val sign, ?_⟩
    rw [show evalPmTerm val sign ∘ Lab = φ from funext fun v ↦ heval (T.vertexLength r v) v rfl]
/-- Any two labelizations `Lab₁, Lab₂` of `(T, r)` satisfy
`labelizationFamily Lab₁ = labelizationFamily Lab₂`. -/
theorem IsTreeLabelization.labelizationFamily_eq {hT : T.IsTree} {r : V}
    {Lab₁ Lab₂ : V → PmTerm} (hLab₁ : IsTreeLabelization hT r Lab₁)
    (hLab₂ : IsTreeLabelization hT r Lab₂) : labelizationFamily Lab₁ = labelizationFamily Lab₂ := by
  rw [hLab₁.labelizationFamily_eq_rootedTreeFamily, hLab₂.labelizationFamily_eq_rootedTreeFamily]
end TreeLabelizationsAndFamilies

private theorem rootedTreeFamily_subset_of_rootedTreeIso {V₁ V₂ : Type*}
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂} {hT₁ : T₁.IsTree} {r₁ : V₁}
    {hT₂ : T₂.IsTree} {r₂ : V₂} (e : SimpleGraph.TreeRootedIso hT₁ r₁ hT₂ r₂) :
    rootedTreeFamily hT₂ r₂ ⊆ rootedTreeFamily hT₁ r₁ := fun _ ⟨φ, hφr, hφc, h⟩ ↦
  h ▸ ⟨φ ∘ e, by simp [Function.comp_apply, e.map_root, hφr],
    fun _ _ hxy ↦ hφc (e.map_isChild_iff.mpr hxy), ((EquivLike.surjective e).range_comp φ).symm⟩
/-- Rooted tree isomorphisms preserve the prime-set family `rootedTreeFamily`. -/
theorem rootedTreeFamily_eq_of_rootedTreeIso {V₁ V₂ : Type*}
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂} {hT₁ : T₁.IsTree} {r₁ : V₁}
    {hT₂ : T₂.IsTree} {r₂ : V₂} (e : SimpleGraph.TreeRootedIso hT₁ r₁ hT₂ r₂) :
    rootedTreeFamily hT₁ r₁ = rootedTreeFamily hT₂ r₂ :=
  Set.Subset.antisymm (rootedTreeFamily_subset_of_rootedTreeIso e.symm)
    (rootedTreeFamily_subset_of_rootedTreeIso e)
end FreeAddMagma


end Papers.arxiv_2407_17692
