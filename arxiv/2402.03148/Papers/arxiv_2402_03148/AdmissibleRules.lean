module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, Kees van Berkel, "Proof Theory
   and Decision Procedures for Deontic STIT Logics", arXiv:2402.03148 (v1),
   https://arxiv.org/abs/2402.03148. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_03148.CutElim

/-!
# Admissible Rules for Proof Search

Formalizes the six admissible inference rules (`fig:admiss-rules-for-proof-search`,
`lem:admissible-rules`) for `G3DS_n^k` used in proof search under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2402_03148.derives_stitsym`, `provable_stitsym`: Admissibility of `Sym_[i]`.
- `Papers.arxiv_2402_03148.derives_stittrans`, `provable_stittrans`: Admissibility of
  `Trans_[i]`.
- `Papers.arxiv_2402_03148.derives_settlc_hp`, `provable_settlc`, `provable_settlc_keep`:
  Admissibility of `□_LC` via height-preserving invertibility of `boxR`.
- `Papers.arxiv_2402_03148.derives_oilc_hp`, `provable_oilc`, `provable_oilc_keep`:
  Admissibility of `⊗_i_LC` via height-preserving invertibility of `oughtR`.
- `Papers.arxiv_2402_03148.provable_stitlc`, `provable_stitlc_of_mem`: Admissibility of
  `[i]_LC` via cut admissibility.
- `Papers.arxiv_2402_03148.provable_stitdialc`, `provable_stitdialc_of_mem`: Admissibility of
  `⟨i⟩_LC` via cut admissibility.

## Source correspondence
- `proofsearch_new.tex` (`fig:admiss-rules-for-proof-search`, `lem:admissible-rules`,
  lines 108–371).
- In the paper's `Pi_1` / `Pi_2` derivation for `[i]_LC` (`proofsearch_new.tex:239-273`),
  `w : [i]φ` appears positively in both cut premises; our proof cuts directly on `w : [i]φ`
  against `w : ⟨i⟩~φ`.
- In the final cut conclusion for `⟨i⟩_LC` (`proofsearch_new.tex:367`), `R_[i]wu` is omitted by a
  typographical slip; our statement retains `R_[i]wu` matching `fig:admiss-rules-for-proof-search`.
-/

namespace Papers.arxiv_2402_03148

public section

/-! ### Symmetry and Transitivity (`Sym_[i]` and `Trans_[i]`) -/

/-- Admissibility of the symmetry rule `Sym_[i]` on height-indexed derivations without cut. -/
def derives_stitsym {n k : ℕ} {Λ : Sequent n} {i : Fin n} {w u : ℕ} {h : ℕ}
    (hrel : (i, w, u) ∈ Λ.rel)
    (d : Derives n k ⟨insert (i, u, w) Λ.rel, Λ.ideal, Λ.gamma⟩ h) :
    Derives n k Λ (h + 2) := by
  refine .ref i w (.euc i w u w (Finset.mem_insert_of_mem hrel) (Finset.mem_insert_self _ _) ?_)
  exact derives_wk_hp d (Sequent.subset_mk
    (fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))
    Finset.Subset.rfl Finset.Subset.rfl)

/-- Admissibility of the symmetry rule `Sym_[i]` on provability. -/
theorem provable_stitsym {n k : ℕ} {Λ : Sequent n} {i : Fin n} {w u : ℕ}
    (hrel : (i, w, u) ∈ Λ.rel)
    (hp : Provable n k ⟨insert (i, u, w) Λ.rel, Λ.ideal, Λ.gamma⟩) :
    Provable n k Λ := by
  rcases (provable_iff n k _).mp hp with ⟨h, ⟨d⟩⟩
  exact (provable_iff n k Λ).mpr ⟨h + 2, ⟨derives_stitsym hrel d⟩⟩

/-- Admissibility of the transitivity rule `Trans_[i]` on height-indexed derivations without cut. -/
def derives_stittrans {n k : ℕ} {Λ : Sequent n} {i : Fin n} {w u v : ℕ} {h : ℕ}
    (hrel₁ : (i, w, u) ∈ Λ.rel) (hrel₂ : (i, u, v) ∈ Λ.rel)
    (d : Derives n k ⟨insert (i, w, v) Λ.rel, Λ.ideal, Λ.gamma⟩ h) :
    Derives n k Λ (h + 3) := by
  refine derives_stitsym hrel₁
    (.euc i u w v (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hrel₂) ?_)
  exact derives_wk_hp d (Sequent.subset_mk
    (fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))
    Finset.Subset.rfl Finset.Subset.rfl)

/-- Admissibility of the transitivity rule `Trans_[i]` on provability. -/
theorem provable_stittrans {n k : ℕ} {Λ : Sequent n} {i : Fin n} {w u v : ℕ}
    (hrel₁ : (i, w, u) ∈ Λ.rel) (hrel₂ : (i, u, v) ∈ Λ.rel)
    (hp : Provable n k ⟨insert (i, w, v) Λ.rel, Λ.ideal, Λ.gamma⟩) :
    Provable n k Λ := by
  rcases (provable_iff n k _).mp hp with ⟨h, ⟨d⟩⟩
  exact (provable_iff n k Λ).mpr ⟨h + 3, ⟨derives_stittrans hrel₁ hrel₂ d⟩⟩

/-! ### Label-Changing Rules for `□` and `⊗_i` (`□_LC` and `⊗_i_LC`) -/

/-- Height-bounded admissibility of the label-changing rule `□_LC` when `u : □φ` is present in
the conclusion sequent. -/
def derives_settlc_hp {n k : ℕ} {Λ : Sequent n} {w u : ℕ} {φ : Formula n} {h : ℕ}
    (hmem : (u, .box φ) ∈ Λ.gamma)
    (d : Derives n k ⟨Λ.rel, Λ.ideal, insert (w, .box φ) Λ.gamma⟩ h) :
    HpDerives n k Λ (h + 1) :=
  let d_inv := derives_boxR_inv_hp w Λ.fresh φ d
  ⟨d_inv.height + 1, Nat.add_le_add_right d_inv.le 1,
    .boxR u Λ.fresh φ hmem Λ.fresh_not_mem_labels d_inv.der⟩

/-- Admissibility of the label-changing rule `□_LC` when `u : □φ` is present in the conclusion. -/
theorem provable_settlc_keep {n k : ℕ} {Λ : Sequent n} {w u : ℕ} {φ : Formula n}
    (hmem : (u, .box φ) ∈ Λ.gamma)
    (hp : Provable n k ⟨Λ.rel, Λ.ideal, insert (w, .box φ) Λ.gamma⟩) :
    Provable n k Λ := by
  rcases (provable_iff n k _).mp hp with ⟨h, ⟨d⟩⟩
  let d' := derives_settlc_hp hmem d
  exact (provable_iff n k Λ).mpr ⟨d'.height, ⟨d'.der⟩⟩

/-- Admissibility of the label-changing rule `□_LC` in exact sequent-rule form. -/
theorem provable_settlc {n k : ℕ} {Λ : Sequent n} {w u : ℕ} {φ : Formula n}
    (hp : Provable n k ⟨Λ.rel, Λ.ideal, insert (w, .box φ) Λ.gamma⟩) :
    Provable n k ⟨Λ.rel, Λ.ideal, insert (u, .box φ) Λ.gamma⟩ := by
  refine provable_settlc_keep (w := w) (Finset.mem_insert_self (u, .box φ) Λ.gamma) ?_
  exact provable_wk hp (Sequent.subset_mk Finset.Subset.rfl Finset.Subset.rfl
    (fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)))

/-- Height-bounded admissibility of the label-changing rule `⊗_i_LC` when `u : ⊗_i φ` is present
in the conclusion sequent. -/
def derives_oilc_hp {n k : ℕ} {Λ : Sequent n} {i : Fin n} {w u : ℕ} {φ : Formula n} {h : ℕ}
    (hmem : (u, .ought i φ) ∈ Λ.gamma)
    (d : Derives n k ⟨Λ.rel, Λ.ideal, insert (w, .ought i φ) Λ.gamma⟩ h) :
    HpDerives n k Λ (h + 1) :=
  let d_inv := derives_oughtR_inv_hp i w Λ.fresh φ d
  ⟨d_inv.height + 1, Nat.add_le_add_right d_inv.le 1,
    .oughtR i u Λ.fresh φ hmem Λ.fresh_not_mem_labels d_inv.der⟩

/-- Admissibility of the label-changing rule `⊗_i_LC` when `u : ⊗_i φ` is present in the
conclusion. -/
theorem provable_oilc_keep {n k : ℕ} {Λ : Sequent n} {i : Fin n} {w u : ℕ} {φ : Formula n}
    (hmem : (u, .ought i φ) ∈ Λ.gamma)
    (hp : Provable n k ⟨Λ.rel, Λ.ideal, insert (w, .ought i φ) Λ.gamma⟩) :
    Provable n k Λ := by
  rcases (provable_iff n k _).mp hp with ⟨h, ⟨d⟩⟩
  let d' := derives_oilc_hp hmem d
  exact (provable_iff n k Λ).mpr ⟨d'.height, ⟨d'.der⟩⟩

/-- Admissibility of the label-changing rule `⊗_i_LC` in exact sequent-rule form. -/
theorem provable_oilc {n k : ℕ} {Λ : Sequent n} {i : Fin n} {w u : ℕ} {φ : Formula n}
    (hp : Provable n k ⟨Λ.rel, Λ.ideal, insert (w, .ought i φ) Λ.gamma⟩) :
    Provable n k ⟨Λ.rel, Λ.ideal, insert (u, .ought i φ) Λ.gamma⟩ := by
  refine provable_oilc_keep (w := w) (Finset.mem_insert_self (u, .ought i φ) Λ.gamma) ?_
  exact provable_wk hp (Sequent.subset_mk Finset.Subset.rfl Finset.Subset.rfl
    (fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)))

/-! ### Label-Changing Rules for `[i]` and `⟨i⟩` (`[i]_LC` and `⟨i⟩_LC`) -/

/-- Admissibility of `[i]_LC` when `R_[i]wu` and `u : [i]φ` belong to the conclusion sequent.
Proved by cutting on `w : [i]φ` against `w : ⟨i⟩~φ`, replacing the slip in the paper's proof
where `w : [i]φ` appeared positively in both cut premises. -/
theorem provable_stitlc_of_mem {n k : ℕ} {Λ : Sequent n} {i : Fin n} {w u v : ℕ} {φ : Formula n}
    (hrel : (i, w, u) ∈ Λ.rel) (hmem : (u, .agBox i φ) ∈ Λ.gamma) (hv : v ∉ Λ.labels)
    (hp : Provable n k ⟨insert (i, w, v) Λ.rel, Λ.ideal, insert (v, φ) Λ.gamma⟩) :
    Provable n k Λ := by
  have hleft : Provable n k ⟨Λ.rel, Λ.ideal, insert (w, .agBox i φ) Λ.gamma⟩ := by
    let Λ₁ : Sequent n := ⟨Λ.rel, Λ.ideal, insert (w, .agBox i φ) Λ.gamma⟩
    have hv₁ : v ∉ Λ₁.labels := by
      intro hv_mem
      apply hv
      rw [Sequent.mem_labels_iff] at hv_mem ⊢
      rcases hv_mem with ⟨j, x, hx⟩ | ⟨j, x, hx⟩ | ⟨j, hj⟩ | ⟨ψ, hψ⟩
      · exact Or.inl ⟨j, x, hx⟩
      · exact Or.inr (Or.inl ⟨j, x, hx⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨j, hj⟩))
      · rcases Finset.mem_insert.mp hψ with hEq | hψ
        · obtain ⟨rfl, _⟩ := Prod.mk.inj hEq
          exact Or.inl ⟨i, u, hrel⟩
        · exact Or.inr (Or.inr (Or.inr ⟨ψ, hψ⟩))
    have hp₁ : Provable n k ⟨insert (i, w, v) Λ₁.rel, Λ₁.ideal, insert (v, φ) Λ₁.gamma⟩ :=
      provable_wk hp (Sequent.subset_mk Finset.Subset.rfl Finset.Subset.rfl
        (fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)))
    rcases (provable_iff n k _).mp hp₁ with ⟨h, ⟨d⟩⟩
    exact (provable_iff n k Λ₁).mpr
      ⟨h + 1, ⟨.agBoxR i w v φ (Finset.mem_insert_self _ _) hv₁ d⟩⟩
  have hright : Provable n k ⟨Λ.rel, Λ.ideal, insert (w, (Formula.agBox i φ).neg) Λ.gamma⟩ := by
    rw [Formula.neg_agBox]
    let Λ₂ : Sequent n := ⟨Λ.rel, Λ.ideal, insert (w, .agDia i φ.neg) Λ.gamma⟩
    change Provable n k Λ₂
    refine provable_stitsym hrel ?_
    let Λ₃ : Sequent n := ⟨insert (i, u, w) Λ₂.rel, Λ₂.ideal, Λ₂.gamma⟩
    let z : ℕ := Λ₃.fresh
    have hz : z ∉ Λ₃.labels := Λ₃.fresh_not_mem_labels
    let Λ₄ : Sequent n := ⟨insert (i, u, z) Λ₃.rel, Λ₃.ideal, insert (z, φ) Λ₃.gamma⟩
    let Λ₅ : Sequent n := ⟨insert (i, w, z) Λ₄.rel, Λ₄.ideal, Λ₄.gamma⟩
    let Λ₆ : Sequent n := ⟨Λ₅.rel, Λ₅.ideal, insert (z, φ.neg) Λ₅.gamma⟩
    have h₆ : Provable n k Λ₆ :=
      provable_generalized_id φ Λ₆ z
        (Finset.mem_insert_of_mem (Finset.mem_insert_self (z, φ) Λ₃.gamma))
        (Finset.mem_insert_self (z, φ.neg) Λ₅.gamma)
    rcases (provable_iff n k Λ₆).mp h₆ with ⟨h, ⟨d₆⟩⟩
    have d₅ : Derives n k Λ₅ (h + 1) :=
      .agDiaR i w z φ.neg (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem (Finset.mem_insert_self (w, .agDia i φ.neg) Λ.gamma)) d₆
    have d₄ : Derives n k Λ₄ (h + 2) :=
      .euc i u w z
        (Finset.mem_insert_of_mem (Finset.mem_insert_self (i, u, w) Λ₂.rel))
        (Finset.mem_insert_self (i, u, z) Λ₃.rel) d₅
    have d₃ : Derives n k Λ₃ (h + 3) :=
      .agBoxR i u z φ (Finset.mem_insert_of_mem hmem) hz d₄
    exact (provable_iff n k Λ₃).mpr ⟨h + 3, ⟨d₃⟩⟩
  exact cut_admissible hleft hright

/-- Admissibility of `[i]_LC` in exact sequent-rule form. -/
theorem provable_stitlc {n k : ℕ} {Λ : Sequent n} {i : Fin n} {w u v : ℕ} {φ : Formula n}
    (hv : v ∉ (⟨insert (i, w, u) Λ.rel, Λ.ideal,
      insert (u, .agBox i φ) Λ.gamma⟩ : Sequent n).labels)
    (hp : Provable n k ⟨insert (i, w, v) (insert (i, w, u) Λ.rel), Λ.ideal,
      insert (v, φ) (insert (u, .agBox i φ) Λ.gamma)⟩) :
    Provable n k ⟨insert (i, w, u) Λ.rel, Λ.ideal, insert (u, .agBox i φ) Λ.gamma⟩ :=
  provable_stitlc_of_mem (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _) hv hp

/-- Admissibility of `⟨i⟩_LC` when `R_[i]wu` and `w : ⟨i⟩φ` belong to the conclusion sequent.
Proved by cutting on `u : ⟨i⟩φ` against `u : [i]~φ`, retaining `R_[i]wu` in the conclusion
(correcting the typographical omission of `R_[i]wu` in the final cut step of the paper's proof). -/
theorem provable_stitdialc_of_mem {n k : ℕ} {Λ : Sequent n} {i : Fin n} {w u : ℕ} {φ : Formula n}
    (hrel : (i, w, u) ∈ Λ.rel) (hmem : (w, .agDia i φ) ∈ Λ.gamma)
    (hp : Provable n k ⟨Λ.rel, Λ.ideal, insert (u, .agDia i φ) (insert (u, φ) Λ.gamma)⟩) :
    Provable n k Λ := by
  have hleft : Provable n k ⟨Λ.rel, Λ.ideal, insert (u, .agDia i φ) Λ.gamma⟩ := by
    let Λ₁ : Sequent n := ⟨Λ.rel, Λ.ideal, insert (u, .agDia i φ) Λ.gamma⟩
    have hp₁ : Provable n k ⟨Λ₁.rel, Λ₁.ideal, insert (u, φ) Λ₁.gamma⟩ :=
      provable_wk hp (Sequent.subset_mk Finset.Subset.rfl Finset.Subset.rfl
        (fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · rcases Finset.mem_insert.mp hx with rfl | hx
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)))
    rcases (provable_iff n k _).mp hp₁ with ⟨h, ⟨d⟩⟩
    exact (provable_iff n k Λ₁).mpr
      ⟨h + 1, ⟨.agDiaR i w u φ hrel (Finset.mem_insert_of_mem hmem) d⟩⟩
  have hright : Provable n k ⟨Λ.rel, Λ.ideal, insert (u, (Formula.agDia i φ).neg) Λ.gamma⟩ := by
    rw [Formula.neg_agDia]
    let Λ₂ : Sequent n := ⟨Λ.rel, Λ.ideal, insert (u, .agBox i φ.neg) Λ.gamma⟩
    change Provable n k Λ₂
    let v : ℕ := Λ₂.fresh
    have hv : v ∉ Λ₂.labels := Λ₂.fresh_not_mem_labels
    let Λ₃ : Sequent n := ⟨insert (i, u, v) Λ₂.rel, Λ₂.ideal, insert (v, φ.neg) Λ₂.gamma⟩
    have h₃ : Provable n k Λ₃ := by
      refine provable_stitsym (Finset.mem_insert_of_mem hrel) ?_
      let Λ₄ : Sequent n := ⟨insert (i, u, w) Λ₃.rel, Λ₃.ideal, Λ₃.gamma⟩
      let Λ₅ : Sequent n := ⟨insert (i, w, v) Λ₄.rel, Λ₄.ideal, Λ₄.gamma⟩
      let Λ₆ : Sequent n := ⟨Λ₅.rel, Λ₅.ideal, insert (v, φ) Λ₅.gamma⟩
      have h₆ : Provable n k Λ₆ :=
        provable_generalized_id φ Λ₆ v
          (Finset.mem_insert_self (v, φ) Λ₅.gamma)
          (Finset.mem_insert_of_mem (Finset.mem_insert_self (v, φ.neg) Λ₂.gamma))
      rcases (provable_iff n k Λ₆).mp h₆ with ⟨h, ⟨d₆⟩⟩
      have d₅ : Derives n k Λ₅ (h + 1) :=
        .agDiaR i w v φ (Finset.mem_insert_self _ _)
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hmem)) d₆
      have d₄ : Derives n k Λ₄ (h + 2) :=
        .euc i u w v
          (Finset.mem_insert_self (i, u, w) Λ₃.rel)
          (Finset.mem_insert_of_mem (Finset.mem_insert_self (i, u, v) Λ₂.rel)) d₅
      exact (provable_iff n k Λ₄).mpr ⟨h + 2, ⟨d₄⟩⟩
    rcases (provable_iff n k Λ₃).mp h₃ with ⟨h, ⟨d₃⟩⟩
    exact (provable_iff n k Λ₂).mpr
      ⟨h + 1, ⟨.agBoxR i u v φ.neg (Finset.mem_insert_self _ _) hv d₃⟩⟩
  exact cut_admissible hleft hright

/-- Admissibility of `⟨i⟩_LC` in exact sequent-rule form. -/
theorem provable_stitdialc {n k : ℕ} {Λ : Sequent n} {i : Fin n} {w u : ℕ} {φ : Formula n}
    (hp : Provable n k ⟨insert (i, w, u) Λ.rel, Λ.ideal,
      insert (u, .agDia i φ) (insert (u, φ) (insert (w, .agDia i φ) Λ.gamma))⟩) :
    Provable n k ⟨insert (i, w, u) Λ.rel, Λ.ideal, insert (w, .agDia i φ) Λ.gamma⟩ :=
  provable_stitdialc_of_mem (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _) hp

end

end Papers.arxiv_2402_03148
