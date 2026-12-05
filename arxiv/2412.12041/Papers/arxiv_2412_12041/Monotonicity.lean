module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnaud Mayeux, "Conjecture: the set of
   prime numbers is supernatural", arXiv:2412.12041 (v1), https://arxiv.org/abs/2412.12041v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_12041.NaturalFunctions

/-!
# Length and Strict Monotonicity of Natural Functions

This module formalizes the minimal word length of a natural function (Definition 1.7),
the preservation lemmas for strictly increasing and constant functions under `+`, `×`, and `∧`
(Lemmas 1.8–1.10), the dichotomy that every natural function is either constant or strictly
increasing (Proposition 1.6), and Remark 1.11 on `n ↦ n^n` from Section 1 of Arnaud Mayeux,
*Conjecture: the set of prime numbers is supernatural* (`arXiv:2412.12041v1`).

## Main declarations

- `Papers.arxiv_2412_12041.naturalLength`: minimal length of a word `σ` with
  `f ∈ applyWord σ symbolSet`.
- `Papers.arxiv_2412_12041.strictMono_add_of_strictMono`,
  `Papers.arxiv_2412_12041.strictMono_mul_of_strictMono`,
  `Papers.arxiv_2412_12041.strictMono_elev_of_strictMono`: closure of strictly increasing
  functions under `+`, `*`, and `pnatElev`.
- `Papers.arxiv_2412_12041.strictMono_add_const`,
  `Papers.arxiv_2412_12041.strictMono_mul_const`,
  `Papers.arxiv_2412_12041.strictMono_elev_const`: closure under operations with a constant on
  the right.
- `Papers.arxiv_2412_12041.strictMono_const_elev_of_ne_one`,
  `Papers.arxiv_2412_12041.const_elev_eq_one`: behavior of `const c ∧ h` for `c ≠ 1` vs `c = 1`.
- `Papers.arxiv_2412_12041.naturalFunction_const_or_strictMono`: every natural function is
  constant or strictly increasing.

## Source correspondence

- `Mayeux_Hard_Conjecture.tex`: Section 1, Proposition 1.6
  (`\label{increa}`, lines 254–291), Definition 1.7 (lines 260–262), Lemma 1.8 (`\label{lem0}`,
  lines 270–274), Lemma 1.9 (`\label{lem1}`, lines 276–280), Lemma 1.10 (`\label{lem2}`,
  lines 282–286), and Remark 1.11 (lines 293–295).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_12041

/-- Existence of a word length witnessing membership in `naturalFunctions`. -/
theorem exists_word_length_of_mem_naturalFunctions {f : ℕ+ → ℕ+} (hf : f ∈ naturalFunctions) :
    ∃ n : ℕ, ∃ σ : List OpLetter, σ.length = n ∧ f ∈ applyWord σ symbolSet := by
  obtain ⟨σ, hσ⟩ := mem_naturalFunctions_iff.mp hf
  exact ⟨σ.length, σ, rfl, hσ⟩

/-- The length of a natural function `f ∈ ℱ_Natural`, defined as the minimum length of a word
`σ` such that `f ∈ applyWord σ symbolSet`. -/
noncomputable def naturalLength (f : ℕ+ → ℕ+) (hf : f ∈ naturalFunctions) : ℕ := by
  classical
  exact Nat.find (exists_word_length_of_mem_naturalFunctions hf)

theorem naturalLength_spec (f : ℕ+ → ℕ+) (hf : f ∈ naturalFunctions) :
    ∃ σ : List OpLetter, σ.length = naturalLength f hf ∧ f ∈ applyWord σ symbolSet := by
  classical
  exact Nat.find_spec (exists_word_length_of_mem_naturalFunctions hf)

theorem naturalLength_le_of_mem_applyWord {f : ℕ+ → ℕ+} (hf : f ∈ naturalFunctions)
    (σ : List OpLetter) (hσ : f ∈ applyWord σ symbolSet) :
    naturalLength f hf ≤ σ.length := by
  classical
  exact Nat.find_min' (exists_word_length_of_mem_naturalFunctions hf) ⟨σ, rfl, hσ⟩

theorem naturalLength_eq_zero_of_mem_symbolSet {f : ℕ+ → ℕ+} (hf : f ∈ naturalFunctions)
    (hs : f ∈ symbolSet) :
    naturalLength f hf = 0 := by
  have hs' : f ∈ applyWord [] symbolSet := by
    rwa [applyWord_nil]
  exact Nat.eq_zero_of_le_zero (naturalLength_le_of_mem_applyWord hf [] hs')

theorem mem_symbolSet_of_naturalLength_eq_zero {f : ℕ+ → ℕ+} (hf : f ∈ naturalFunctions)
    (h0 : naturalLength f hf = 0) :
    f ∈ symbolSet := by
  obtain ⟨σ, hlen, hσ⟩ := naturalLength_spec f hf
  rw [h0] at hlen
  cases σ with
  | nil => rwa [applyWord_nil] at hσ
  | cons _ _ => simp at hlen

theorem naturalLength_eq_succ_decomp {f : ℕ+ → ℕ+} (hf : f ∈ naturalFunctions) {n : ℕ}
    (hn : naturalLength f hf = n + 1) :
    ∃ (g h : ℕ+ → ℕ+) (hg : g ∈ naturalFunctions) (hh : h ∈ naturalFunctions),
      naturalLength g hg ≤ n ∧ naturalLength h hh ≤ n ∧
      (f = g + h ∨ f = g * h ∨ f = fun x ↦ pnatElev (g x) (h x)) := by
  obtain ⟨σ, hlen, hσ⟩ := naturalLength_spec f hf
  rw [hn] at hlen
  cases σ with
  | nil => simp at hlen
  | cons L τ =>
      have hτlen : τ.length = n := Nat.succ.inj hlen
      have hnot : f ∉ applyWord τ symbolSet := by
        intro hmem
        have hle := naturalLength_le_of_mem_applyWord hf τ hmem
        omega
      rw [applyWord_cons] at hσ
      cases L with
      | add =>
          rw [OpLetter.apply_add, mem_addOp_iff] at hσ
          rcases hσ with hmem | ⟨g, hgτ, h, hhτ, rfl⟩
          · exact (hnot hmem).elim
          · have hg : g ∈ naturalFunctions := applyWord_subset_naturalFunctions τ hgτ
            have hh : h ∈ naturalFunctions := applyWord_subset_naturalFunctions τ hhτ
            exact ⟨g, h, hg, hh,
              hτlen ▸ naturalLength_le_of_mem_applyWord hg τ hgτ,
              hτlen ▸ naturalLength_le_of_mem_applyWord hh τ hhτ,
              Or.inl rfl⟩
      | mul =>
          rw [OpLetter.apply_mul, mem_mulOp_iff] at hσ
          rcases hσ with hmem | ⟨g, hgτ, h, hhτ, rfl⟩
          · exact (hnot hmem).elim
          · have hg : g ∈ naturalFunctions := applyWord_subset_naturalFunctions τ hgτ
            have hh : h ∈ naturalFunctions := applyWord_subset_naturalFunctions τ hhτ
            exact ⟨g, h, hg, hh,
              hτlen ▸ naturalLength_le_of_mem_applyWord hg τ hgτ,
              hτlen ▸ naturalLength_le_of_mem_applyWord hh τ hhτ,
              Or.inr (Or.inl rfl)⟩
      | elev =>
          rw [OpLetter.apply_elev, mem_elevOp_iff] at hσ
          rcases hσ with hmem | ⟨g, hgτ, h, hhτ, rfl⟩
          · exact (hnot hmem).elim
          · have hg : g ∈ naturalFunctions := applyWord_subset_naturalFunctions τ hgτ
            have hh : h ∈ naturalFunctions := applyWord_subset_naturalFunctions τ hhτ
            exact ⟨g, h, hg, hh,
              hτlen ▸ naturalLength_le_of_mem_applyWord hg τ hgτ,
              hτlen ▸ naturalLength_le_of_mem_applyWord hh τ hhτ,
              Or.inr (Or.inr rfl)⟩

section MonotonicityHelpers

theorem pnatElev_lt_pnatElev_left {a₁ a₂ b : ℕ+} (ha : a₁ < a₂) :
    pnatElev a₁ b < pnatElev a₂ b := by
  change ((pnatElev a₁ b : ℕ+) : ℕ) < ((pnatElev a₂ b : ℕ+) : ℕ)
  rw [coe_pnatElev, coe_pnatElev]
  exact Nat.pow_lt_pow_left ha b.pos.ne'

theorem pnatElev_lt_pnatElev_right {a b₁ b₂ : ℕ+} (ha : 1 < a) (hb : b₁ < b₂) :
    pnatElev a b₁ < pnatElev a b₂ := by
  change ((pnatElev a b₁ : ℕ+) : ℕ) < ((pnatElev a b₂ : ℕ+) : ℕ)
  rw [coe_pnatElev, coe_pnatElev]
  exact Nat.pow_lt_pow_right ha hb

theorem pnatElev_lt_pnatElev {a₁ a₂ b₁ b₂ : ℕ+} (ha : a₁ < a₂) (hb : b₁ < b₂) :
    pnatElev a₁ b₁ < pnatElev a₂ b₂ := by
  have ha2 : 1 < a₂ := lt_of_le_of_lt a₁.pos ha
  exact (pnatElev_lt_pnatElev_left ha).trans (pnatElev_lt_pnatElev_right ha2 hb)

theorem strictMono_add_of_strictMono {h g : ℕ+ → ℕ+}
    (hh : StrictMono h) (hg : StrictMono g) :
    StrictMono (h + g) :=
  fun _ _ hij ↦ add_lt_add (hh hij) (hg hij)

theorem strictMono_mul_of_strictMono {h g : ℕ+ → ℕ+}
    (hh : StrictMono h) (hg : StrictMono g) :
    StrictMono (h * g) :=
  fun _ _ hij ↦ Nat.mul_lt_mul'' (hh hij) (hg hij)

theorem strictMono_elev_of_strictMono {h g : ℕ+ → ℕ+}
    (hh : StrictMono h) (hg : StrictMono g) :
    StrictMono (fun n ↦ pnatElev (h n) (g n)) :=
  fun _ _ hij ↦ pnatElev_lt_pnatElev (hh hij) (hg hij)

theorem strictMono_add_const {h : ℕ+ → ℕ+} (hh : StrictMono h) (c : ℕ+) :
    StrictMono (h + Function.const ℕ+ c) :=
  fun _ _ hij ↦ add_lt_add_left (hh hij) c

theorem strictMono_mul_const {h : ℕ+ → ℕ+} (hh : StrictMono h) (c : ℕ+) :
    StrictMono (h * Function.const ℕ+ c) :=
  fun _ _ hij ↦ Nat.mul_lt_mul_of_pos_right (hh hij) c.pos

theorem strictMono_elev_const {h : ℕ+ → ℕ+} (hh : StrictMono h) (c : ℕ+) :
    StrictMono (fun n ↦ pnatElev (h n) c) :=
  fun _ _ hij ↦ pnatElev_lt_pnatElev_left (hh hij)

theorem strictMono_const_elev_of_ne_one {h : ℕ+ → ℕ+} (hh : StrictMono h) {c : ℕ+}
    (hc : c ≠ 1) :
    StrictMono (fun n ↦ pnatElev c (h n)) := by
  have hc1 : 1 < c := lt_of_le_of_ne c.pos hc.symm
  exact fun _ _ hij ↦ pnatElev_lt_pnatElev_right hc1 (hh hij)

theorem const_elev_eq_one (h : ℕ+ → ℕ+) :
    (fun n ↦ pnatElev (Function.const ℕ+ 1 n) (h n)) = Function.const ℕ+ 1 := by
  ext n
  simp

/-- Lemma 1.8 on the subtype `naturalFunctions`: sums, products, and
elevations of strictly increasing natural functions are strictly increasing. -/
theorem naturalFun_lem0 (h g : naturalFunctions)
    (hh : StrictMono h.1) (hg : StrictMono g.1) :
    StrictMono (naturalFunctionsElevation.add h g).1 ∧
    StrictMono (naturalFunctionsElevation.mul h g).1 ∧
    StrictMono (naturalFunctionsElevation.elev h g).1 := by
  simp only [naturalFunctionsElevation_add_coe, naturalFunctionsElevation_mul_coe,
    naturalFunctionsElevation_elev_coe]
  exact ⟨strictMono_add_of_strictMono hh hg,
    strictMono_mul_of_strictMono hh hg,
    strictMono_elev_of_strictMono hh hg⟩

/-- Lemma 1.9 on the subtype `naturalFunctions`: adding, multiplying, or
elevating a strictly increasing natural function by a constant natural function yields a strictly
increasing function. -/
theorem naturalFun_lem1 (h g : naturalFunctions)
    (hh : StrictMono h.1) (hg : ∃ c : ℕ+, g.1 = Function.const ℕ+ c) :
    StrictMono (naturalFunctionsElevation.add h g).1 ∧
    StrictMono (naturalFunctionsElevation.mul h g).1 ∧
    StrictMono (naturalFunctionsElevation.elev h g).1 := by
  obtain ⟨c, hc⟩ := hg
  simp only [naturalFunctionsElevation_add_coe, naturalFunctionsElevation_mul_coe,
    naturalFunctionsElevation_elev_coe, hc]
  exact ⟨strictMono_add_const hh c, strictMono_mul_const hh c, strictMono_elev_const hh c⟩

/-- Lemma 1.10 on the subtype `naturalFunctions`: for strictly increasing `h`
and constant `g`, `g ∧ h` is constant equal to `1` if `g = 1`, and strictly increasing
otherwise. -/
theorem naturalFun_lem2 (h g : naturalFunctions)
    (hh : StrictMono h.1) (hg : ∃ c : ℕ+, g.1 = Function.const ℕ+ c) :
    (g.1 = Function.const ℕ+ 1 → (naturalFunctionsElevation.elev g h).1 = Function.const ℕ+ 1) ∧
    (g.1 ≠ Function.const ℕ+ 1 → StrictMono (naturalFunctionsElevation.elev g h).1) := by
  obtain ⟨c, hc⟩ := hg
  simp only [naturalFunctionsElevation_elev_coe]
  refine ⟨fun h1 ↦ ?_, fun hne ↦ ?_⟩
  · rw [h1]
    exact const_elev_eq_one h.1
  · have hc1 : c ≠ 1 := fun h1 ↦ hne (hc.trans (congrArg _ h1))
    rw [hc]
    exact strictMono_const_elev_of_ne_one hh hc1

end MonotonicityHelpers

private theorem naturalFunction_const_or_strictMono_of_length_le :
    ∀ (n : ℕ) (f : ℕ+ → ℕ+) (hf : f ∈ naturalFunctions),
      naturalLength f hf ≤ n → (∃ c : ℕ+, f = Function.const ℕ+ c) ∨ StrictMono f
  | 0, f, hf, hle => by
      have hs := mem_symbolSet_of_naturalLength_eq_zero hf (Nat.eq_zero_of_le_zero hle)
      rcases mem_symbolSet_iff.mp hs with rfl | ⟨c, rfl⟩
      · exact Or.inr strictMono_id
      · exact Or.inl ⟨c, rfl⟩
  | n + 1, f, hf, hle => by
      rcases Nat.lt_or_eq_of_le hle with hlt | heq
      · exact naturalFunction_const_or_strictMono_of_length_le n f hf (Nat.lt_succ_iff.mp hlt)
      · obtain ⟨g, h, hg, hh, hglen, hhlen, hform⟩ := naturalLength_eq_succ_decomp hf heq
        have ihg := naturalFunction_const_or_strictMono_of_length_le n g hg hglen
        have ihh := naturalFunction_const_or_strictMono_of_length_le n h hh hhlen
        rcases hform with rfl | rfl | rfl
        · rcases ihg with ⟨cg, rfl⟩ | hsg <;> rcases ihh with ⟨ch, rfl⟩ | hsh
          · exact Or.inl ⟨cg + ch, rfl⟩
          · rw [add_comm]
            exact Or.inr (strictMono_add_const hsh cg)
          · exact Or.inr (strictMono_add_const hsg ch)
          · exact Or.inr (strictMono_add_of_strictMono hsg hsh)
        · rcases ihg with ⟨cg, rfl⟩ | hsg <;> rcases ihh with ⟨ch, rfl⟩ | hsh
          · exact Or.inl ⟨cg * ch, rfl⟩
          · rw [mul_comm]
            exact Or.inr (strictMono_mul_const hsh cg)
          · exact Or.inr (strictMono_mul_const hsg ch)
          · exact Or.inr (strictMono_mul_of_strictMono hsg hsh)
        · rcases ihg with ⟨cg, rfl⟩ | hsg <;> rcases ihh with ⟨ch, rfl⟩ | hsh
          · exact Or.inl ⟨pnatElev cg ch, rfl⟩
          · by_cases hcg1 : cg = 1
            · subst hcg1
              exact Or.inl ⟨1, const_elev_eq_one h⟩
            · exact Or.inr (strictMono_const_elev_of_ne_one hsh hcg1)
          · exact Or.inr (strictMono_elev_const hsg ch)
          · exact Or.inr (strictMono_elev_of_strictMono hsg hsh)

/-- Proposition 1.6: Every natural function `f ∈ ℱ_Natural` is either
constant or strictly increasing. -/
theorem naturalFunction_const_or_strictMono {f : ℕ+ → ℕ+} (hf : f ∈ naturalFunctions) :
    (∃ c : ℕ+, f = Function.const ℕ+ c) ∨ StrictMono f :=
  naturalFunction_const_or_strictMono_of_length_le (naturalLength f hf) f hf le_rfl

theorem strictMono_of_not_const {f : ℕ+ → ℕ+} (hf : f ∈ naturalFunctions)
    (hnc : ¬ ∃ c : ℕ+, f = Function.const ℕ+ c) :
    StrictMono f :=
  (naturalFunction_const_or_strictMono hf).resolve_left hnc

theorem injective_of_not_const {f : ℕ+ → ℕ+} (hf : f ∈ naturalFunctions)
    (hnc : ¬ ∃ c : ℕ+, f = Function.const ℕ+ c) :
    Function.Injective f :=
  (strictMono_of_not_const hf hnc).injective

theorem infinite_range_of_not_const {f : ℕ+ → ℕ+} (hf : f ∈ naturalFunctions)
    (hnc : ¬ ∃ c : ℕ+, f = Function.const ℕ+ c) :
    (Set.range f).Infinite := by
  have : Infinite ℕ+ := Infinite.of_injective Nat.succPNat Nat.succPNat_injective
  exact Set.infinite_range_of_injective (injective_of_not_const hf hnc)

section RemarkSelfPow

/-- Remark 1.11 (first part): The map `ℕ → ℕ`, `n ↦ n^n` is not constant. -/
theorem nat_self_pow_not_const :
    ¬ ∃ c : ℕ, (fun n : ℕ ↦ n ^ n) = Function.const ℕ c := by
  rintro ⟨c, hc⟩
  have h1 : (1 : ℕ) ^ (1 : ℕ) = c := congrFun hc 1
  have h2 : (2 : ℕ) ^ (2 : ℕ) = c := congrFun hc 2
  omega

/-- Remark 1.11 (second part): The map `ℕ → ℕ`, `n ↦ n^n` is not strictly increasing since
`0^0 = 1^1`. -/
theorem nat_self_pow_not_strictMono :
    ¬ StrictMono (fun n : ℕ ↦ n ^ n) := by
  intro hsm
  have hlt := hsm (zero_lt_one : (0 : ℕ) < 1)
  norm_num at hlt

/-- Remark 1.11 (third part): The restriction `n ↦ n^n` to `ℕ+` is a strictly increasing
natural function. -/
theorem pnat_self_pow_mem_naturalFunctions :
    (fun n : ℕ+ ↦ pnatElev n n) ∈ naturalFunctions :=
  elev_mem_naturalFunctions id_mem_naturalFunctions id_mem_naturalFunctions

theorem pnat_self_pow_strictMono :
    StrictMono (fun n : ℕ+ ↦ pnatElev n n) :=
  strictMono_elev_of_strictMono strictMono_id strictMono_id

end RemarkSelfPow

end Papers.arxiv_2412_12041
