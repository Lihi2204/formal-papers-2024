module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angel Y. He, Mark Holmes, "All In: Give me
   your money!", arXiv:2410.15329, https://arxiv.org/abs/2410.15329. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15329.CertYZPart24

/-!
# Auxiliary Certificate Subtrees (Part 25) for `CertYZ`

Supporting integer-scaled branch-and-bound subtrees for `Papers.arxiv_2410_15329.CertSwapYZ`.
-/

public section

namespace Papers.arxiv_2410_15329

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1257 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨0, (-3), 1⟩), (1, .nonneg ⟨2, 1, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1258 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-5), 2, 0⟩), (1, .pos ⟨1, 0, 0⟩), (2, .nonneg ⟨2, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1259 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-1), 3, (-1)⟩), (1, .pos ⟨0, (-3), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1260 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨1, 0, 0⟩), (2, .nonneg ⟨2, (-1), 0⟩), (1, .pos ⟨(-6), 2, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1261 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (2, .nonneg ⟨2, (-1), 0⟩), (1, .pos ⟨(-5), 5, (-1)⟩),
    (1, .pos ⟨0, (-3), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1262 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-6), 6, (-1)⟩), (3, .nonneg ⟨2, (-1), 0⟩), (1, .pos ⟨0, (-3), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1263 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨0, (-1), 1⟩), (1, .pos ⟨0, (-3), 1⟩), (2, .pos ⟨0, 2, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1264 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨3, 5, (-3)⟩), (1, .pos ⟨1, 0, 0⟩), (4, .pos ⟨(-1), 1, 0⟩),
    (3, .pos ⟨0, (-3), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1265 : List (ℕ × LinAtom) :=
  [(4, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨4, 2, (-2)⟩), (2, .pos ⟨0, (-3), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1266 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨(-1), 3, (-1)⟩), (1, .pos ⟨0, (-3), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1267 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨2, 1, (-1)⟩), (2, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨0, (-3), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1268 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-3), 0, 1⟩), (1, .nonneg ⟨(-3), 3, (-1)⟩), (3, .nonneg ⟨2, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1269 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨1, 2, (-1)⟩), (1, .pos ⟨0, (-3), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1270 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨(-1), (-1), 1⟩), (1, .pos ⟨3, (-1), (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1271 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨7, (-3), (-1)⟩), (4, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨(-3), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1272 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-3), 0, 1⟩), (1, .nonneg ⟨5, (-2), (-1)⟩), (2, .pos ⟨(-1), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1273 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-3), 0, 1⟩), (1, .nonneg ⟨6, 1, (-2)⟩), (1, .pos ⟨(-3), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1274 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨2, (-1), 0⟩), (1, .pos ⟨(-4), 1, 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1275 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-3), 0, 1⟩), (3, .nonneg ⟨2, (-1), 0⟩), (1, .pos ⟨(-3), 3, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1276 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨(-5), 5, (-1)⟩), (1, .pos ⟨1, 0, 0⟩), (2, .nonneg ⟨2, (-1), 0⟩),
    (1, .pos ⟨0, (-3), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1277 : List (ℕ × LinAtom) :=
  [(3, .nonneg ⟨2, (-1), 0⟩), (1, .pos ⟨0, (-3), 1⟩), (1, .nonneg ⟨(-6), 6, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1278 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨2, (-1), 0⟩), (1, .nonneg ⟨(-4), 4, (-1)⟩),
    (1, .pos ⟨0, (-3), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1279 : List (ℕ × LinAtom) :=
  [(4, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨5, (-3), (-1)⟩), (1, .nonneg ⟨(-1), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1280 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-3), 0, 1⟩), (2, .pos ⟨1, 0, 0⟩), (3, .nonneg ⟨2, (-1), 0⟩),
    (1, .nonneg ⟨(-5), 3, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1281 : List (ℕ × LinAtom) :=
  [(3, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨6, (-2), (-1)⟩), (1, .pos ⟨(-3), (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1282 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨10, 0, (-3)⟩), (2, .pos ⟨1, 0, 0⟩), (3, .pos ⟨(-1), 1, 0⟩),
    (3, .pos ⟨(-3), (-1), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1283 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨0, (-1), 1⟩), (1, .pos ⟨0, (-3), 1⟩), (2, .nonneg ⟨0, 2, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1284 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨3, 1, (-1)⟩), (2, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨(-1), (-3), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1285 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (4, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨3, 5, (-3)⟩),
    (3, .pos ⟨0, (-3), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1286 : List (ℕ × LinAtom) :=
  [
    (2, .nonneg ⟨3, 1, (-1)⟩), (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-7), 7, (-1)⟩),
    (3, .pos ⟨0, (-3), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1287 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨3, 1, (-1)⟩), (1, .pos ⟨(-6), 4, 0⟩), (2, .pos ⟨0, (-3), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1288 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨3, 1, (-1)⟩), (1, .pos ⟨1, 0, 0⟩), (2, .nonneg ⟨(-5), 3, 0⟩),
    (3, .pos ⟨0, (-3), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1289 : List (ℕ × LinAtom) :=
  [
    (2, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨2, (-1), 0⟩), (1, .pos ⟨(-4), 4, (-1)⟩),
    (1, .pos ⟨0, (-3), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1290 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨3, 1, (-1)⟩), (1, .nonneg ⟨(-6), 0, 1⟩), (1, .pos ⟨1, 0, 0⟩),
    (1, .pos ⟨2, (-1), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1291 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨3, 1, (-1)⟩), (1, .pos ⟨(-7), 1, 1⟩), (2, .pos ⟨2, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1292 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨3, 1, (-1)⟩), (1, .nonneg ⟨(-7), 0, 1⟩), (2, .pos ⟨1, 0, 0⟩),
    (1, .pos ⟨2, (-1), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1293 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨3, 1, (-1)⟩), (3, .pos ⟨1, 0, 0⟩), (6, .pos ⟨(-1), 1, 0⟩),
    (1, .pos ⟨0, (-7), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1294 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨3, 1, (-1)⟩), (2, .pos ⟨(-1), 1, 0⟩), (1, .pos ⟨(-1), (-3), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1295 : List (ℕ × LinAtom) :=
  [(2, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨2, 4, (-2)⟩), (2, .pos ⟨0, (-3), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1296 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨1, 0, 0⟩), (6, .pos ⟨(-1), 1, 0⟩), (1, .nonneg ⟨5, 3, (-3)⟩),
    (3, .pos ⟨0, (-3), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1297 : List (ℕ × LinAtom) :=
  [(1, .nonneg ⟨3, 1, (-1)⟩), (1, .pos ⟨(-3), 2, 0⟩), (1, .pos ⟨0, (-3), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1298 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨3, 1, (-1)⟩), (1, .pos ⟨(-7), 0, 1⟩), (2, .pos ⟨1, 0, 0⟩),
    (1, .pos ⟨2, (-1), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1299 : List (ℕ × LinAtom) :=
  [
    (2, .nonneg ⟨3, 1, (-1)⟩), (1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨(-7), 7, (-1)⟩),
    (3, .pos ⟨0, (-3), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1300 : List (ℕ × LinAtom) :=
  [
    (3, .nonneg ⟨3, 1, (-1)⟩), (1, .pos ⟨1, 0, 0⟩), (3, .pos ⟨0, (-3), 1⟩),
    (2, .pos ⟨(-5), 3, 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1301 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨3, 1, (-1)⟩), (1, .pos ⟨1, 0, 0⟩), (1, .pos ⟨(-6), 0, 1⟩),
    (1, .pos ⟨2, (-1), 0⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1302 : List (ℕ × LinAtom) :=
  [
    (1, .nonneg ⟨3, 1, (-1)⟩), (2, .nonneg ⟨(-2), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩),
    (1, .pos ⟨0, (-3), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1303 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨(-3), 0, 1⟩), (2, .pos ⟨1, 0, 0⟩), (3, .nonneg ⟨2, (-1), 0⟩),
    (1, .pos ⟨(-5), 3, (-1)⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1304 : List (ℕ × LinAtom) :=
  [(3, .nonneg ⟨(-2), 1, 0⟩), (1, .pos ⟨0, (-3), 1⟩), (1, .nonneg ⟨6, 0, (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1305 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-9), 1, 0⟩), (7, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨2, (-1), 0⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1306 : List (ℕ × LinAtom) :=
  [
    (1, .pos ⟨3, 1, (-1)⟩), (2, .nonneg ⟨(-2), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩),
    (1, .pos ⟨0, (-3), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1307 : List (ℕ × LinAtom) :=
  [(2, .nonneg ⟨(-2), 1, 0⟩), (1, .nonneg ⟨4, 1, (-1)⟩), (1, .pos ⟨0, (-3), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1308 : List (ℕ × LinAtom) :=
  [
    (5, .nonneg ⟨(-2), 1, 0⟩), (4, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨6, 1, (-2)⟩),
    (2, .pos ⟨0, (-3), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1309 : List (ℕ × LinAtom) :=
  [
    (9, .nonneg ⟨(-2), 1, 0⟩), (1, .nonneg ⟨13, 0, (-3)⟩), (5, .pos ⟨1, 0, 0⟩),
    (3, .pos ⟨0, (-3), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1310 : List (ℕ × LinAtom) :=
  [
    (4, .nonneg ⟨(-2), 1, 0⟩), (1, .pos ⟨1, 0, 0⟩), (1, .nonneg ⟨7, (-1), (-1)⟩),
    (1, .pos ⟨0, (-3), 1⟩)
  ]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1311 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨(-3), 0, 1⟩), (3, .nonneg ⟨(-2), 1, 0⟩), (1, .nonneg ⟨9, (-3), (-1)⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1312 : List (ℕ × LinAtom) :=
  [(3, .nonneg ⟨(-2), 1, 0⟩), (1, .nonneg ⟨6, (-2), (-1)⟩), (1, .pos ⟨0, (-1), 1⟩)]

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_fk1313 : List (ℕ × LinAtom) :=
  [(1, .pos ⟨6, 0, (-1)⟩), (3, .nonneg ⟨(-2), 1, 0⟩), (1, .pos ⟨0, (-3), 1⟩)]

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n102_leaf1 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk3, yz_fk1257, yz_fk58, yz_fk1258
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk71,
            yz_fk62, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1259
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk71,
            yz_fk62, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1260
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk71,
            yz_fk62, yz_fk49, yz_fk71, yz_fk980, yz_fk58, yz_fk55
          ],
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk25, yz_fk7, yz_fk450, yz_fk1261
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1259
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1260
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk25, yz_fk67, yz_fk56, yz_fk1262
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk11, yz_fk65, yz_fk370, yz_fk51
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk11, yz_fk65, yz_fk370, yz_fk371
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk11, yz_fk62, yz_fk58, yz_fk1259
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk11, yz_fk62, yz_fk58, yz_fk1260
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk11, yz_fk53, yz_fk372, yz_fk1263
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk11, yz_fk53, yz_fk372, yz_fk373
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk71,
            yz_fk62, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1259
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk71,
            yz_fk62, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1260
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk71,
            yz_fk62, yz_fk49, yz_fk71, yz_fk980, yz_fk58, yz_fk55
          ],
        yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk71,
            yz_fk2, yz_fk412, yz_fk13, yz_fk2, yz_fk450, yz_fk1259
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk71,
            yz_fk2, yz_fk412, yz_fk71, yz_fk65, yz_fk450, yz_fk764
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk71, yz_fk980, yz_fk58, yz_fk55
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1264],
        yz_eP 0 [yz_fk1265], yz_eP 0 [yz_fk764], yz_eP 0 [yz_fk764],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1266],
        yz_eN (-1), yz_eP 0 [yz_fk1259], yz_eP 0 [yz_fk1259],
        yz_eP 0 [yz_fk1267], yz_eP 0 [yz_fk1267], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk65], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk1268], yz_eN (-1), yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk1264],
        yz_eP 0 [yz_fk1265], yz_eP 0 [yz_fk764], yz_eP 0 [yz_fk764],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1266],
        yz_eN (-1), yz_eP 0 [yz_fk1269], yz_eP 0 [yz_fk1269],
        yz_eP 0 [yz_fk1270], yz_eP 0 [yz_fk1270], yz_eN (-1),
        yz_eP 0 [yz_fk980], yz_eP 0 [yz_fk980], yz_eP 0 [yz_fk1271],
        yz_eP 0 [yz_fk1266], yz_eP 0 [yz_fk1272], yz_eP 0 [yz_fk764],
        yz_eP 0 [yz_fk764], yz_eP 0 [yz_fk1273], yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk1274], yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk772], yz_eP 0 [yz_fk772], yz_eP 0 [yz_fk1275],
        yz_eP 0 [yz_fk51], yz_eN (-1), yz_eP 0 [yz_fk1266],
        yz_eP 0 [yz_fk1276], yz_eP 0 [yz_fk65], yz_eP 0 [yz_fk1266],
        yz_eN (-1), yz_eP 0 [yz_fk55], yz_eP 0 [yz_fk55],
        yz_eP 0 [yz_fk1277], yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk1278],
        yz_eP 0 [yz_fk1279], yz_eP 0 [yz_fk62], yz_eN (-1),
        yz_eP 0 [yz_fk1280], yz_eP 0 [yz_fk1281], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk775], yz_eP 0 [yz_fk1282],
        yz_eP 0 [yz_fk1266], yz_eN (-1), yz_eP 0 [yz_fk1283], yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk59], yz_eP 0 [yz_fk50],
        yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50],
        yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50],
        yz_eP 0 [yz_fk50]])

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n102_leaf2 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk3, yz_fk1257, yz_fk58, yz_fk1258
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk71,
            yz_fk62, yz_fk49, yz_fk1284, yz_fk760, yz_fk49, yz_fk1285
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk71,
            yz_fk62, yz_fk49, yz_fk1284, yz_fk760, yz_fk49, yz_fk1259
          ],
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk71,
            yz_fk62, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1259
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk71,
            yz_fk62, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1260
          ],
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk25, yz_fk1268, yz_fk49, yz_fk1286
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk25, yz_fk1268, yz_fk49, yz_fk1287
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk25, yz_fk7, yz_fk450, yz_fk1261
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1259
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1260
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk25, yz_fk67, yz_fk56, yz_fk1262
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk25, yz_fk47, yz_fk1288, yz_fk1289
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk11, yz_fk65, yz_fk370, yz_fk51
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk11, yz_fk65, yz_fk370, yz_fk371
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk11, yz_fk62, yz_fk58, yz_fk1259
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk11, yz_fk62, yz_fk58, yz_fk1260
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk11, yz_fk53, yz_fk372, yz_fk1263
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk11, yz_fk53, yz_fk372, yz_fk373
          ],
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk0, yz_fk792, yz_fk1290, yz_fk794
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk0, yz_fk792, yz_fk1290, yz_fk1291
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk71,
            yz_fk62, yz_fk49, yz_fk1284, yz_fk760, yz_fk49, yz_fk1285
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk71,
            yz_fk62, yz_fk49, yz_fk1284, yz_fk760, yz_fk49, yz_fk1259
          ],
        yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk71,
            yz_fk62, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1259
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk71,
            yz_fk62, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1260
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk71,
            yz_fk2, yz_fk412, yz_fk13, yz_fk2, yz_fk450, yz_fk1259
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk46, yz_fk300, yz_fk1292, yz_fk1291
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk1293], yz_eP 0 [yz_fk1293], yz_eP 0 [yz_fk1294],
        yz_eP 0 [yz_fk1294], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1264],
        yz_eP 0 [yz_fk1265], yz_eP 0 [yz_fk1295], yz_eP 0 [yz_fk1296],
        yz_eP 0 [yz_fk1294], yz_eP 0 [yz_fk1294], yz_eP 0 [yz_fk980],
        yz_eP 0 [yz_fk980], yz_eP 0 [yz_fk1266], yz_eN (-1),
        yz_eP 0 [yz_fk1259], yz_eP 0 [yz_fk1259], yz_eP 0 [yz_fk1267],
        yz_eP 0 [yz_fk1267], yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk65], yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1297],
        yz_eP 0 [yz_fk1297], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk1264], yz_eP 0 [yz_fk1265],
        yz_eP 0 [yz_fk1295], yz_eP 0 [yz_fk1296], yz_eP 0 [yz_fk1294],
        yz_eP 0 [yz_fk1294], yz_eP 0 [yz_fk980], yz_eP 0 [yz_fk980],
        yz_eP 0 [yz_fk1266], yz_eN (-1), yz_eP 0 [yz_fk1269],
        yz_eP 0 [yz_fk1269], yz_eP 0 [yz_fk1270], yz_eP 0 [yz_fk1270],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1266],
        yz_eP 0 [yz_fk1272], yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk980], yz_eP 0 [yz_fk980], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk1298], yz_eP 0 [yz_fk1298], yz_eP 0 [yz_fk1274],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk772],
        yz_eP 0 [yz_fk772], yz_eP 0 [yz_fk1275], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk1299], yz_eP 0 [yz_fk1266], yz_eP 0 [yz_fk1276],
        yz_eP 0 [yz_fk65], yz_eP 0 [yz_fk1266], yz_eN (-1),
        yz_eP 0 [yz_fk55], yz_eP 0 [yz_fk55], yz_eP 0 [yz_fk1277],
        yz_eP 0 [yz_fk62], yz_eP 0 [yz_fk1278], yz_eP 0 [yz_fk1279],
        yz_eP 0 [yz_fk62], yz_eN (-1), yz_eP 0 [yz_fk1300],
        yz_eP 0 [yz_fk1300], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk775], yz_eN (-1), yz_eP 0 [yz_fk1266], yz_eN (-1),
        yz_eP 0 [yz_fk1283], yz_eN (-1), yz_eP 0 [yz_fk1301],
        yz_eP 0 [yz_fk1301], yz_eP 0 [yz_fk59], yz_eP 0 [yz_fk50],
        yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50],
        yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50],
        yz_eP 0 [yz_fk50]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n102 : BndCert :=
  (.branch (.pos ⟨(-3), (-1), 1⟩)
  yz_n102_leaf1
  yz_n102_leaf2)

/-- Defining equation for `yz_n102`. -/
lemma yz_n102_def : yz_n102 =
  (.branch (.pos ⟨(-3), (-1), 1⟩)
  yz_n102_leaf1
  yz_n102_leaf2) := rfl

/-- Auxiliary leaf subtree for `CertSwapYZ`. -/
@[expose] def yz_n103_leaf2 : BndCert :=
  (.leaf [] [
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk486, yz_fk1, yz_fk58, yz_fk1275
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk486, yz_fk1, yz_fk58, yz_fk368
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk3,
            yz_fk1, yz_fk49, yz_fk3, yz_fk1257, yz_fk58, yz_fk1258
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk71,
            yz_fk62, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1259
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk71,
            yz_fk62, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1260
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk71, yz_fk1, yz_fk48, yz_fk71,
            yz_fk62, yz_fk49, yz_fk71, yz_fk1302, yz_fk58, yz_fk55
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1259
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk7, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1260
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk25, yz_fk67, yz_fk56, yz_fk1262
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk488, yz_fk47, yz_fk370, yz_fk1303
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk488, yz_fk47, yz_fk370, yz_fk404
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk11, yz_fk65, yz_fk370, yz_fk51
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk11,
            yz_fk47, yz_fk56, yz_fk11, yz_fk65, yz_fk370, yz_fk371
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk11, yz_fk62, yz_fk58, yz_fk1259
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk11, yz_fk62, yz_fk58, yz_fk1260
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk11, yz_fk53, yz_fk372, yz_fk1263
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk11, yz_fk53, yz_fk372, yz_fk373
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk0, yz_fk47, yz_fk49, yz_fk0,
            yz_fk53, yz_fk58, yz_fk0, yz_fk1304, yz_fk199, yz_fk1305
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk71,
            yz_fk62, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1259
          ],
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk71,
            yz_fk62, yz_fk49, yz_fk11, yz_fk62, yz_fk58, yz_fk1260
          ],
        yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk71,
            yz_fk62, yz_fk49, yz_fk71, yz_fk1302, yz_fk58, yz_fk55
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 1
          [
            yz_fk46, yz_fk47, yz_fk48, yz_fk46, yz_fk2, yz_fk49, yz_fk46,
            yz_fk122, yz_fk58, yz_fk71, yz_fk1302, yz_fk58, yz_fk55
          ],
        yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0, yz_e0,
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761],
        yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk761], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1),
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1264],
        yz_eP 0 [yz_fk1265], yz_eP 0 [yz_fk1306], yz_eP 0 [yz_fk1306],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1266],
        yz_eN (-1), yz_eP 0 [yz_fk1259], yz_eP 0 [yz_fk1259],
        yz_eP 0 [yz_fk1267], yz_eP 0 [yz_fk1267], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk490], yz_eP 0 [yz_fk490], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk1268], yz_eP 0 [yz_fk1307], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125],
        yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk125], yz_eP 0 [yz_fk1264],
        yz_eP 0 [yz_fk1265], yz_eP 0 [yz_fk1306], yz_eP 0 [yz_fk1306],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1266],
        yz_eN (-1), yz_eP 0 [yz_fk412], yz_eP 0 [yz_fk412],
        yz_eP 0 [yz_fk412], yz_eP 0 [yz_fk412], yz_eP 0 [yz_fk412],
        yz_eP 0 [yz_fk412], yz_eP 0 [yz_fk412], yz_eP 0 [yz_fk412],
        yz_eP 0 [yz_fk412], yz_eP 0 [yz_fk412], yz_eP 0 [yz_fk1306],
        yz_eP 0 [yz_fk1306], yz_eP 0 [yz_fk1308], yz_eP 0 [yz_fk1309],
        yz_eN (-1), yz_eN (-1), yz_eN (-1), yz_eP 0 [yz_fk1310], yz_eN (-1),
        yz_eN (-1), yz_eP 0 [yz_fk1274], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk52],
        yz_eP 0 [yz_fk52], yz_eP 0 [yz_fk772], yz_eP 0 [yz_fk772],
        yz_eP 0 [yz_fk1275], yz_eP 0 [yz_fk51], yz_eN (-1),
        yz_eP 0 [yz_fk1266], yz_eP 0 [yz_fk492], yz_eP 0 [yz_fk492],
        yz_eP 0 [yz_fk1266], yz_eN (-1), yz_eP 0 [yz_fk55],
        yz_eP 0 [yz_fk55], yz_eP 0 [yz_fk1277], yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk493], yz_eP 0 [yz_fk493], yz_eP 0 [yz_fk62],
        yz_eP 0 [yz_fk1311], yz_eP 0 [yz_fk1280], yz_eP 0 [yz_fk1312],
        yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk51], yz_eP 0 [yz_fk1313],
        yz_eP 0 [yz_fk1313], yz_eP 0 [yz_fk1266], yz_eN (-1),
        yz_eP 0 [yz_fk1283], yz_eP 0 [yz_fk1310], yz_eN (-1), yz_eN (-1),
        yz_eP 0 [yz_fk59], yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50],
        yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50],
        yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50], yz_eP 0 [yz_fk50]])

/-- Auxiliary branch-and-bound certificate data for `CertSwapYZ`. -/
@[expose] def yz_n103 : BndCert :=
  (.branch (.pos ⟨2, (-1), 0⟩)
  yz_n102
  yz_n103_leaf2)

/-- Defining equation for `yz_n103`. -/
lemma yz_n103_def : yz_n103 =
  (.branch (.pos ⟨2, (-1), 0⟩)
  yz_n102
  yz_n103_leaf2) := rfl

end Papers.arxiv_2410_15329
