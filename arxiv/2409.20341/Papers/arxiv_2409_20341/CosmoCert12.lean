module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Lairez, Aleksandr Storozhenko,
   "Conway's cosmological theorem and automata theory", arXiv:2409.20341,
   https://arxiv.org/abs/2409.20341, DOI: https://doi.org/10.1080/00029890.2025.2549225.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_20341.CosmoDFAs1

/-!
# Cosmological Step Certificates (Day 1, 2)

Kernel-verified `CosmoStepCert` inclusion proofs for Day 1, 2
of Section 3.3 of `arXiv:2409.20341`.

## Main results

- `cosmoStep_1_sound`: atomic factors of `audioactive u` for `u ∈ D_0` lie in `D_1`.
- `cosmoStep_2_sound`: atomic factors of `audioactive u` for `u ∈ D_1` lie in `D_2`.
-/

namespace Papers.arxiv_2409_20341

public section

private abbrev nd := NatTree.node
private abbrev lf := NatTree.leaf
private def cosmoCert1P0 : Bucket4Set where
  depth := 6
  isEmpty := false
  entryBits := 20
  entryMask := 0xfffff
  c1 := 1248014695
  c2 := 1819171249
  s1 := 17
  s2 := 19
  tree :=
    let t0 : NatTree :=
      nd
       (nd
        (nd (lf 0x384061c4020a81109007) (lf 0x424102500d12c130dc18))
        (nd (lf 0x9c16) (lf 0x3ac1319c0a05005)))
       (nd (nd (lf 0x41408) (lf 0x1cc040980906c12)) (nd (lf 0x2440b0a00f) (lf 0x2540e2480c)))
    let t1 : NatTree :=
      nd
       (nd (nd (lf 0x3dc0a) (lf 0x26c15)) (nd (lf 0x1c8030940806811) (lf 0x1d408)))
       (nd (nd (lf 0x4200f) (lf 0x2040214804144060a410)) (nd (lf 0x9005) (lf 0x498090701305809)))
    let t2 : NatTree :=
      nd
       (nd (nd (lf 0x4880324c040ec12) (lf 0x4940822c12)) (nd (lf 0x1c80c02410) (lf 0x3a00f)))
       (nd
        (nd (lf 0x458091f0131ec151d00d) (lf 0x49005210050a817))
        (nd (lf 0x803) (lf 0x1ac131a815)))
    let t3 : NatTree :=
      nd
       (nd (nd (lf 0x470131241005c18) (lf 0)) (nd (lf 0x48c040f013) (lf 0x46c1223013218091e814)))
       (nd
        (nd (lf 0x3ec133e8153880422811) (lf 0xc04))
        (nd (lf 0x4a8111d40e1600f) (lf 0x1c40b0200f)))
    let t4 : NatTree :=
      nd
       (nd
        (nd (lf 0x1a410208030d408) (lf 0x3a815214081e81112815))
        (nd (lf 0x41005) (lf 0x45c161200f00001)))
       (nd
        (nd (lf 0x42c121d8090d005) (lf 0xb013))
        (nd (lf 0x18804184060e41001c18) (lf 0x4600f45007)))
    let t5 : NatTree :=
      nd
       (nd (nd (lf 0xe00f00402) (lf 0)) (nd (lf 0x20c040d8090ac12) (lf 0x45408428111ec12)))
       (nd
        (nd (lf 0x4641016c1316815) (lf 0x484023c8043c4060e811))
        (nd (lf 0x4301341809) (lf 0x1d005)))
    let t6 : NatTree :=
      nd
       (nd (nd (lf 0x15c0a) (lf 0x27013258094ac1201019)) (nd (lf 0) (lf 0x3e4101641009c18)))
       (nd (nd (lf 0x468171a00f) (lf 0x600f)) (nd (lf 0) (lf 0x2c12)))
    let t7 : NatTree :=
      nd
       (nd (nd (lf 0x3a410) (lf 0x41c180540802811)) (nd (lf 0x39c0a11c0a) (lf 0x4b0130141a)))
       (nd (nd (lf 0x268140301301809) (lf 0)) (nd (lf 0x3e00f) (lf 0x108041040606410)))
    nd (nd (nd t0 t1) (nd t2 t3)) (nd (nd t4 t5) (nd t6 t7))

private def cosmoCert1P1 : Bucket4Set where
  depth := 7
  isEmpty := false
  entryBits := 35
  entryMask := 0x7ffffffff
  c1 := 318195239
  c2 := 1452329125
  s1 := 17
  s2 := 19
  tree :=
    let t0 : NatTree :=
      nd
       (nd
        (nd (lf 0x2493b012074e6a0540524ec04807b9d408) (lf 0x2a109005))
        (nd (lf 0x12ac5408822a9d40e) (lf 0xa842c04c1454ea07025589809)))
       (nd
        (nd (lf 0x3ff698804) (lf 0x5153b012090e5b04c1154ec04820396c13))
        (nd (lf 0xffda6101811552806807ba7013) (lf 0x3850c01e06c84b04dffac6e0c007ba540e)))
    let t1 : NatTree :=
      nd
       (nd
        (nd (lf 0x9ee7602406dcec04807b9d809) (lf 0x9c96c13))
        (nd (lf 0x3ff69a815) (lf 0xe9cc402007ba500d)))
       (nd
        (nd (lf 0x1154e205802c3ac13) (lf 0x1454e205825589408))
        (nd (lf 0xa2a7c04c11552a0701a10e811) (lf 0x4231281008aa9c04c0924ea0400a49d408)))
    let t2 : NatTree :=
      nd
       (nd
        (nd (lf 0xa84270600b2654088010c1408) (lf 0))
        (nd (lf 0x3642401e05084803c0610900780621200f) (lf 0xa842602404e5f40a805109809)))
       (nd
        (nd (lf 0x8aa9102c0b265809803bcac12) (lf 0x7ba480c))
        (nd (lf 0) (lf 0x4231502e06862a05c0d086e0c0102c1408)))
    let t3 : NatTree :=
      nd
       (nd
        (nd (lf 0x4f73980805932b04801de54088010c1809) (lf 0x36e7301004e5e402007ba440b))
        (nd (lf 0x3642482005084904003dcf609006212410) (lf 0xe142802808285005)))
       (nd
        (nd (lf 0x8aa920300924e802803bcb013) (lf 0x15084a04005109408))
        (nd (lf 0xb08600f) (lf 0x5210a00a040b0602405842802805085005)))
    let t4 : NatTree :=
      nd
       (nd
        (nd (lf 0x3a73401e040b0904006dce80280510b013) (lf 0x5153d02809ee7401411b9060200d720c04))
        (nd (lf 0x2842502a03084a0540310940a8010c2c12) (lf 0x5421401e09ee7c04c1334b60980510a00f)))
       (nd
        (nd (lf 0x45539018040b0b04803dd2c048010c2410) (lf 0))
        (nd (lf 0x7fed348200a421904011b9020100d720402) (lf 0xffd6340141508540880510a811)))
    let t5 : NatTree :=
      nd
       (nd
        (nd (lf 0x20585022030842010031084020010c200f) (lf 0x11b9080280d721005))
        (nd (lf 0x1ffb4d0078010c3013) (lf 0xa84290400e9cd20800510a410)))
       (nd
        (nd (lf 0x81618098010c2811) (lf 0x11b91809822aa5809))
        (nd (lf 0x11b9040180d720803) (lf 0x5421582407c84803c0816100780510ac12)))
    let t6 : NatTree :=
      nd
       (nd
        (nd (lf 0x4231482006862904005842c04809c94406) (lf 0xa4216024121cae05020395c0a))
        (nd (lf 0x4553a01a070a1904006dcf809807b9f013) (lf 0x956290400924e602009cbe00f)))
       (nd
        (nd (lf 0x4231582406862b0480924f60900a49ec12) (lf 0x4f73900609562b048108c4c04802c38406))
        (nd (lf 0x26694406) (lf 0x4238a00e0686260240b264c04803bc9408)))
    let t7 : NatTree :=
      nd
       (nd
        (nd (lf 0x51539018090e51018101ca203002c39c0a) (lf 0xa421706005842e0c005085c18))
        (nd (lf 0x3642381405084702806108e05006211c0a) (lf 0x4cd2b81408aa7c04c0b264a04009cbe410)))
       (nd
        (nd (lf 0x2493e026036e7b0480524f809827b9ec12) (lf 0x2558a00f))
        (nd (lf 0x70a1706004e4ae05008285c18) (lf 0x4ab1602608462803c0d0c5007803bc9809)))
    let t8 : NatTree :=
      nd
       (nd
        (nd (lf 0x5210c01e020a1a04403dce80280508600f) (lf 0xa2a730101154e602005145c16))
        (nd (lf 0x5210e02606843502005843809805087013) (lf 0x492710080524e201005146817)))
       (nd
        (nd (lf 0x3850e02602c21a04414843408805086811) (lf 0x1842482008dc860241154f40a00d721809))
        (nd (lf 0x1f212410) (lf 0x1b73900602927301004143007807b9c803)))
    let t9 : NatTree :=
      nd
       (nd
        (nd (lf 0x3431200e02c21904004143609005086410) (lf 0x20a1c04c11b90a0400d721408))
        (nd (lf 0x1454e80681a10d809) (lf 0x24939006036e710080524e401821189007)))
       (nd
        (nd (lf 0x3e42100806c84201005843609005086c12) (lf 0x5153d82a08aa7b0540f90820301b210406))
        (nd (lf 0x14210804) (lf 0x1493a00a0272fb04c04143208007b9cc04)))
    let t10 : NatTree :=
      nd
       (nd
        (nd (lf 0x343160260684340140161d0078010c1005) (lf 0x121cb208020396410))
        (nd (lf 0x3ff58d809) (lf 0x99a5803c108c5809805145408)))
       (nd
        (nd (lf 0x1d39ac13) (lf 0))
        (nd (lf 0x9c9600f) (lf 0x2842080c040b0401406108203006210406)))
    let t11 : NatTree :=
      nd
       (nd (nd (lf 0x2c3a410) (lf 0)) (nd (lf 0x211c5408) (lf 0x956240141334b208005145809)))
       (nd
        (nd (lf 0x1ffac6a04027b9d408) (lf 0x1b73a810070a1a044028a2803805109005))
        (nd (lf 0x7fed35826090e5803c101cb007809c96410) (lf 0x211c6817)))
    let t12 : NatTree :=
      nd
       (nd
        (nd (lf 0xf74980801451b04802842c04802c3a815) (lf 0x3ff58f013))
        (nd (lf 0xffd63803c121ca402020394804) (lf 0x99a5a0541155360a8211c5809)))
       (nd
        (nd (lf 0xe143609007ba6814) (lf 0x846270580e9cc20301a189c16))
        (nd (lf 0xffda67029ffac7408809c96815) (lf 0x4238b82c070a1602404142c04805146410)))
    let t13 : NatTree :=
      nd
       (nd
        (nd (lf 0xe9cce05005147013) (lf 0x1334a402022aa4c04))
        (nd (lf 0x1ffac7208025589c18) (lf 0x3850a810020a15020028a3007802c38804)))
       (nd
        (nd (lf 0x272f101804e4a402007ba6c15) (lf 0x22aa6814))
        (nd (lf 0xffd63b048121cb40a820396815) (lf 0x5210a81007c84702805842a04005085408)))
    let t14 : NatTree :=
      nd
       (nd
        (nd (lf 0x211c600f) (lf 0xd0878098102c1c18))
        (nd (lf 0x108e380981a10e00f) (lf 0x46e4582405932301006b91609003bc8803)))
       (nd
        (nd (lf 0x9ee7a04406dcf408807b9e811) (lf 0xb2642010010c1c18))
        (nd (lf 0x2842582603084b04c0f909609806212c13) (lf 0x3bc9005)))
    let t15 : NatTree :=
      nd
       (nd
        (nd (lf 0x847190400924f40880a49e811) (lf 0))
        (nd (lf 0x3e42502a06c84a0540d087208005109c18) (lf 0x2c99200a035c8c04c04e5ee05003bc8c04)))
       (nd
        (nd (lf 0xf7388040a421b04813dce2010211c6c12) (lf 0x46e4502205932200c06b91408803bc8402))
        (nd (lf 0xd0c4a0401a10ec12) (lf 0)))
    nd
     (nd (nd (nd t0 t1) (nd t2 t3)) (nd (nd t4 t5) (nd t6 t7)))
     (nd (nd (nd t8 t9) (nd t10 t11)) (nd (nd t12 t13) (nd t14 t15)))

private def cosmoCert1Bad2 : Bucket4Set where
  depth := 0
  isEmpty := true
  entryBits := 20
  entryMask := 0xfffff
  c1 := 1
  c2 := 1
  s1 := 0
  s2 := 0
  tree :=
    lf 0

private def cosmoCert_1 : CosmoStepCert where
  p0 := cosmoCert1P0
  p1 := cosmoCert1P1
  bad2 := cosmoCert1Bad2

private theorem cosmoCert_1_init :
    cosmoCert_1.p0.contains (packCosmo0 0 0 0) = true := rfl

private theorem cosmoCert_1_p0 :
    cosmoCert_1.p0.checkAll (checkP0Entry atomCompactDFA cosmoDFA_1 cosmoCert_1) = true := rfl

private theorem cosmoCert_1_p1_c0 :
    checkRange (cosmoCert_1.p1.checkBucket (checkP1Entry atomCompactDFA cosmoDFA_1 cosmoCert_1))
      128 6 0 = true := rfl
private theorem cosmoCert_1_p1_c1 :
    checkRange (cosmoCert_1.p1.checkBucket (checkP1Entry atomCompactDFA cosmoDFA_1 cosmoCert_1))
      128 6 64 = true := rfl
private theorem cosmoCert_1_p1 :
    cosmoCert_1.p1.checkAll (checkP1Entry atomCompactDFA cosmoDFA_1 cosmoCert_1) = true := by
  apply Bucket4Set.checkAll_of_checkRange
  exact checkRange_of_halves cosmoCert_1_p1_c0 cosmoCert_1_p1_c1

private theorem cosmoCert_1_p2 :
    cosmoCert_1.bad2.checkAll (checkP2Entry atomCompactDFA cosmoCert_1) = true := rfl

private theorem cosmoCert_1_check :
    cosmoCert_1.check atomCompactDFA cosmoDFA_1 = true :=
  CosmoStepCert.check_of_parts cosmoCert_1_init cosmoCert_1_p0
    cosmoCert_1_p1 cosmoCert_1_p2

/-- Day-1 inclusion step: every atomic factor of `audioactive u` for
`u ∈ atomCompactDFA` (`u ∈ DayOne`) is accepted by `cosmoDFA_1`. -/
theorem cosmoStep_1_sound (u v : List Sym)
    (hu : atomCompactDFA.acceptsNat (u.map fun a ↦ a.toFin.val) = true)
    (hu_day : u ∈ DayOne) (hv : IsAtomicFactor v (audioactive u)) :
    cosmoDFA_1.acceptsNat (v.map fun a ↦ a.toFin.val) = true :=
  CosmoStepCert.sound atomCompactDFA cosmoDFA_1 cosmoCert_1 cosmoCert_1_check
    rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide)
    u v hu hu_day hv

private def cosmoCert2P0 : Bucket4Set where
  depth := 6
  isEmpty := false
  entryBits := 20
  entryMask := 0xfffff
  c1 := 144101001
  c2 := 1534066293
  s1 := 17
  s2 := 19
  tree :=
    let t0 : NatTree :=
      nd
       (nd (nd (lf 0x1d00d0941201818) (lf 0)) (nd (lf 0x1a414) (lf 0x4842a4141238409)))
       (nd
        (nd (lf 0x1040909c08054250200e) (lf 0x3c41d2542711c13))
        (nd (lf 0x490154882b1602409c0f) (lf 0x4200e3e02439c0b19c17)))
    let t1 : NatTree :=
      nd
       (nd
        (nd (lf 0x3c4090501c) (lf 0x3a414228051882205c28))
        (nd (lf 0x1d01a1881b0d02006024) (lf 0x4880645c171441109c17)))
       (nd
        (nd (lf 0x464141200e09010) (lf 0x454211041d06805))
        (nd (lf 0x24c0f1c82b) (lf 0x410103a01409c2305c0e)))
    let t2 : NatTree :=
      nd
       (nd
        (nd (lf 0x45c291082200c0f) (lf 0x1601409818))
        (nd (lf 0x4941245016418183dc17) (lf 0x3a0241c4191081b05020)))
       (nd
        (nd (lf 0x4901f19c13) (lf 0x20406184090d4250a00e))
        (nd (lf 0x25818210201c80f05421) (lf 0x1cc0f1480f06414)))
    let t3 : NatTree :=
      nd
       (nd
        (nd (lf 0) (lf 0x3c80f1d0200d01c09007))
        (nd (lf 0x1d41211c1701003) (lf 0x48c0f2501a1c806)))
       (nd
        (nd (lf 0x38411244191841d) (lf 0x2080f1a00e124140a014))
        (nd (lf 0x4201415c0b0d010) (lf 0x3c82200806)))
    let t4 : NatTree :=
      nd
       (nd (nd (lf 0x39c171d42109c29) (lf 0)) (nd (lf 0x120140d4120901605818) (lf 0x600e)))
       (nd
        (nd (lf 0x414253e00e3dc0b) (lf 0x1a0241080f0dc0f02414))
        (nd (lf 0x1c40614409094254880f) (lf 0x1c41415c1301c04)))
    let t5 : NatTree :=
      nd
       (nd
        (nd (lf 0x4101c248261d42718411) (lf 0x41c283dc131c81b0a024))
        (nd (lf 0x4902048406420240901c) (lf 0x48414)))
       (nd
        (nd (lf 0x3e0141d01f11c0b) (lf 0x498184280538822))
        (nd (lf 0x1c40c1600e0e41406014) (lf 0x41c0e45c230d4210a805)))
    let t6 : NatTree :=
      nd
       (nd
        (nd (lf 0x3880f1481b090200140a) (lf 0x458181c82610411))
        (nd (lf 0x39c131e80514822) (lf 0x1c42a1a0140d81800402)))
       (nd
        (nd (lf 0x494211880f0a41400001) (lf 0x494254600e3881b09421))
        (nd (lf 0x414211d01502805) (lf 0x424140e00e05010)))
    let t7 : NatTree :=
      nd
       (nd
        (nd (lf 0x1202405c0f) (lf 0x41c0f2141215c17))
        (nd (lf 0x3e4143841d) (lf 0x1441d410203a00e1d818)))
       (nd
        (nd (lf 0x4a8050e805) (lf 0x460141d42519c0b05412))
        (nd (lf 0x460243c81b3c4111d41e) (lf 0x16414)))
    nd (nd (nd t0 t1) (nd t2 t3)) (nd (nd t4 t5) (nd t6 t7))

private def cosmoCert2P1 : Bucket4Set where
  depth := 8
  isEmpty := false
  entryBits := 35
  entryMask := 0x7ffffffff
  c1 := 1640423193
  c2 := 827940329
  s1 := 17
  s2 := 19
  tree :=
    let t0 : NatTree :=
      nd
       (nd
        (nd (lf 0x40109c0f) (lf 0x17ae7405416084e07809cbe024))
        (nd (lf 0x4973a02a139a51024171cae09802c3a414) (lf 0x779105618da510242f9cae09857395c13)))
       (nd
        (nd (lf 0xd272c8280c4e590501324e81001249d020) (lf 0x218e590501da4e81002e396414))
        (nd (lf 0) (lf 0xee21381e16dc8203c06b90407802c39c13)))
    let t1 : NatTree :=
      nd
       (nd
        (nd (lf 0x824248280dc8490501190920a05d212414) (lf 0xf04248281c0849050101cc20e81e212414))
        (nd (lf 0x419ca40785849cc0f) (lf 0x7e50a82417ce5203c2b9ca40781d10e805)))
       (nd
        (nd (lf 0xf472901e194a140702f5ce80f81f28501c) (lf 0x3d94300707218a014))
        (nd (lf 0x1806280502734b01202039a00e) (lf 0xca50c01c192e7407c26ac480800d722805)))
    let t2 : NatTree :=
      nd
       (nd (nd (lf 0x321c5818) (lf 0x2c38409)) (nd (lf 0x3ff69a00e) (lf 0x3e24e21501249c42a)))
       (nd
        (nd (lf 0x102314028135625094428c500a004145c23) (lf 0xb83140280faa72098190c500a028a9c826))
        (nd (lf 0x779202a17ce510242b9ca204883394409) (lf 0x1e8e510241d1ca20482e394409)))
    let t3 : NatTree :=
      nd
       (nd
        (nd (lf 0x21c8480503fdce81002e396024) (lf 0xbe72c048139a5704c185ce810024b9d020))
        (nd (lf 0xffd6350944490900a01d10d020) (lf 0x5d212014)))
       (nd
        (nd (lf 0xda7288221a0a180383314300700828600e) (lf 0x184240280508480500f943007002c3a024))
        (nd (lf 0xbe72882215ce510442d10900a01d10dc0f) (lf 0x9ab120400d88480501a34b20a033589020)))
    let t4 : NatTree :=
      nd
       (nd
        (nd (lf 0x10c72882220084702c171ca2088174c9421) (lf 0x407340481f4e51044189ca208869394411))
        (nd (lf 0x1397904401042805001de4407802c3881b) (lf 0xfc4238161b884702c1b108e05865285425)))
       (nd
        (nd (lf 0x7472b8160b8e5702c16084a12889211c0b) (lf 0xae72b816094e5702c02908e05802c38411))
        (nd (lf 0xffea9509c35908e05809c94822) (lf 0x43908e0582f211c0b)))
    let t5 : NatTree :=
      nd
       (nd
        (nd (lf 0x40731044170625084138c4e0b83c189421) (lf 0xc031382e1806250842e0c4e0b83c189c17))
        (nd (lf 0xffd63a0140f10820486e210409) (lf 0x390c4a1085a210409)))
       (nd
        (nd (lf 0x2734a411034694822) (lf 0xc973882817ae710501c5ce20a024b9c414))
        (nd (lf 0x87210409) (lf 0x7fed338161ac84102418084810009cbe00e)))
    let t6 : NatTree :=
      nd
       (nd
        (nd (lf 0x9cbc81b) (lf 0x6438b846060b0408004e5ee05809c94411))
        (nd (lf 0x1ffd5220c83b49c406) (lf 0x4c93880c05d32203c3e24e2030010c2014)))
       (nd
        (nd (lf 0x7b285c0f) (lf 0x7feb1a842060b0703c0ba644158010c1425))
        (nd (lf 0xd642101e19c84203c1690840780521080f) (lf 0xb442101e05084203c0610840786e21080f)))
    let t7 : NatTree :=
      nd
       (nd
        (nd (lf 0x5849c806) (lf 0x3e24e4030010c1c0f))
        (nd (lf 0xda7290441f4e520881a34a208831394822) (lf 0x7feb1a040218e52088171ca4110182c2014)))
       (nd
        (nd (lf 0xf89388281612710500924e20a00a49c414) (lf 0x182c1425))
        (nd (lf 0x9cd2b81600ef250840161c4110010c1020) (lf 0x7feb1b81e18da5702c2734a40d83ea9cc0f)))
    let t8 : NatTree :=
      nd
       (nd
        (nd (lf 0x7173900c0b0429050125ce403003bc8c0f) (lf 0xee214828094e580500f942c0c002c3a014))
        (nd (lf 0x419cb00a062589010) (lf 0xb093a842ffea940680924ea1080a49d421)))
       (nd (nd (lf 0x7a396014) (lf 0x321c600e)) (nd (lf 0xba64810009cbc80f) (lf 0x182c1c28)))
    let t9 : NatTree :=
      nd
       (nd
        (nd (lf 0) (lf 0xe43138521806270a42e0c4e148174c9425))
        (nd (lf 0xd64240280bc8480501190900a005212014) (lf 0xdc4240282008480503f10900a0010c1c28)))
       (nd (nd (lf 0x7c49d01f) (lf 0)) (nd (lf 0) (lf 0x1249d01f)))
    let t10 : NatTree :=
      nd
       (nd
        (nd (lf 0x11042382e05d3210a8035d280d003bc9425) (lf 0x2e99181e0492720180524e4030010c2414))
        (nd (lf 0x41108e0b87b285010) (lf 0x74434070020a30120010c1412)))
       (nd
        (nd (lf 0x1ffac6a09041211c17) (lf 0x430a0143314280805d211c17))
        (nd (lf 0xf89390560d42170380924e415823211c17) (lf 0x1a821703834142808037211c17)))
    let t11 : NatTree :=
      nd
       (nd
        (nd (lf 0x312c4a1085d210822) (lf 0xbd73900c135625084209084110182c2414))
        (nd (lf 0x1f1274054325ce40301249d015) (lf 0x5d32407c0c160a09003bc9020)))
       (nd
        (nd (lf 0xc973a8420788420881c5cea10824b9d421) (lf 0x82210822))
        (nd (lf 0xf04210441d8a170383a8c4a10827189421) (lf 0x7e50b81c21062508414942e0701f285c0e)))
    let t12 : NatTree :=
      nd
       (nd
        (nd (lf 0x3c42101e1356290501b108407808285010) (lf 0xca50a0200faa740680f942808006ba4c0f))
        (nd (lf 0) (lf 0x1f54ea13828a9d427)))
       (nd
        (nd (lf 0x10e42101e1a821a0142734ae0b834695c17) (lf 0xca50c0480d421a0140e886a0900b086805))
        (nd (lf 0xff73a8241806290502e0c520a03c18a414) (lf 0x6173a82409c62905001de421501f286024)))
    let t13 : NatTree :=
      nd
       (nd
        (nd (lf 0x77109421) (lf 0x40109421))
        (nd (lf 0x9c95c17) (lf 0x7feb1b03017ce5206c20084c0c05739481b)))
       (nd
        (nd (lf 0x802148280fca1a0141494340281f286805) (lf 0xffda6203c171ca40d876286805))
        (nd (lf 0xe431202c1806240582e0c480b03c189016) (lf 0x3a8c480b027189016)))
    let t14 : NatTree :=
      nd
       (nd
        (nd (lf 0x419cae05838b9cc0f) (lf 0x4973981e192e7303c2f9cae05828a9c419))
        (nd (lf 0xfa72b82e1b4e5705c2b9cae0b831395c17) (lf 0x10c72b82e139a510442f5ce60782e395c17)))
       (nd
        (nd (lf 0x190e30120182c1421) (lf 0))
        (nd (lf 0xf893a8240992750480924ea09002c39c17) (lf 0xd7388181e8e5702c1da4ea090010c101c)))
    let t15 : NatTree :=
      nd
       (nd
        (nd (lf 0xca50b0300b48410743d942c0c0010c1421) (lf 0xd050b030198a160600f10820e808285818))
        (nd (lf 0x1a0a1703c33142e07808285c0f) (lf 0x4a728812194a1703c101cc40781f285c0f)))
       (nd
        (nd (lf 0xd74b0300b484705dffd5260780414600e) (lf 0xf042382e1c084705c2008480801e211c17))
        (nd (lf 0xf042401c1c08480384110900701e21200e) (lf 0xd7488320dc848038119090070182c101c)))
    let t16 : NatTree :=
      nd
       (nd
        (nd (lf 0) (lf 0xf893b0301612760600924ec0c00a49d818))
        (nd (lf 0x65285c0e) (lf 0x79285c0e)))
       (nd
        (nd (lf 0x3e24e40781d10d010) (lf 0))
        (nd (lf 0xae72c0280272580382f9cb00a004145016) (lf 0x2493901e0e8e58050190e2e1482e396014)))
    let t17 : NatTree :=
      nd
       (nd
        (nd (lf 0xbd73d00a0c2e7a014125cf402806b9e805) (lf 0x7fb9e805))
        (nd (lf 0x4146414) (lf 0x861007002c39c0b)))
       (nd
        (nd (lf 0xfa72c8281b4e590501f54ec0c028a9d818) (lf 0xba42382608c84704c101cce0b8174c9412))
        (nd (lf 0xae72c82817ce5905026ac540283358a805) (lf 0)))
    let t18 : NatTree :=
      nd
       (nd
        (nd (lf 0x3b49c80f) (lf 0xba42404809927203c119090123ff699c17))
        (nd (lf 0xf250d00a18062708c190e2a10809cbe014) (lf 0x194a1a0142e0c4e118182c1c0e)))
       (nd (nd (lf 0x3bc9412) (lf 0)) (nd (lf 0x81189c23) (lf 0xffd639050428c4e1187c49e805)))
    let t19 : NatTree :=
      nd
       (nd
        (nd (lf 0x26ac4e0783b49e805) (lf 0xc4b1381e09927a0140924f402835085020))
        (nd (lf 0xce42081213562606016908204805210409) (lf 0x6c420812050841024312c4c0c00c210409)))
       (nd
        (nd (lf 0xd410a0401d46260602734b00a027189818) (lf 0xc6d2c0280f06260600e886c0c0010c1c0e))
        (nd (lf 0x9cbc41d) (lf 0xbd73b0300e2e76060125cec0c01d10d421)))
    let t20 : NatTree :=
      nd
       (nd
        (nd (lf 0xae72904417ce520882734a20e8182c2805) (lf 0))
        (nd (lf 0xb6e4500a1a4e5208801de44030010c1010) (lf 0xb6e428240c8714058101cd00a00d721412)))
       (nd
        (nd (lf 0x3ff58d01c) (lf 0x3ff58d010))
        (nd (lf 0x1d10e414) (lf 0x139a580381a34b007004145421)))
    let t21 : NatTree :=
      nd
       (nd
        (nd (lf 0xb442381603084702c0a108e0582d21081b) (lf 0xba42381608c84702c0f10840d85f395c17))
        (nd (lf 0x8242401c0b04260600c160808006ba5427) (lf 0xd272b82e1dc4260601690900705d21200e)))
       (nd
        (nd (lf 0x2208480382f5cea10809cbdc17) (lf 0x66b128240e2e7407c190e320a024b9d01f))
        (nd (lf 0x8242082215ce5809016908208823210411) (lf 0xf04208222088410440f108208888210411)))
    let t22 : NatTree :=
      nd
       (nd
        (nd (lf 0x7e50c0280c4e580382f9cb00701f286014) (lf 0x10c72c01c1d8a180502e90820882e39600e))
        (nd (lf 0x6e4210440b484208811908411002c3841d) (lf 0xe04210440dc841044441084110174c8806)))
       (nd
        (nd (lf 0xae72883a17ce5107405842810002c3a00e) (lf 0xe431401c0492710182f5cea0902e39441d))
        (nd (lf 0xc031401c0c042a014125cea0900410a805) (lf 0x10831401c1706280380f942a12870210411)))
    let t23 : NatTree :=
      nd
       (nd
        (nd (lf 0) (lf 0x1ffb4d00a0174c9015))
        (nd (lf 0xf893a0401d8a140801f54e20c80b085c0e) (lf 0x7fed308220b042a01402084e040010c1818)))
       (nd
        (nd (lf 0xb093a03e1c862708c190c4e1180a49d01f) (lf 0xca50a0400fca140803c942810029285020))
        (nd (lf 0x3e50a0400d42180500584300a004145c29) (lf 0x6a086014)))
    let t24 : NatTree :=
      nd
       (nd
        (nd (lf 0x10c2024) (lf 0x390c4e0b82039a414))
        (nd (lf 0x18084a09004109412) (lf 0x420c4e0b8174c9818)))
       (nd
        (nd (lf 0x16dc81018101cce0980d720406) (lf 0x3ff698409))
        (nd (lf 0x7218a024) (lf 0xffda610743a8c4e0b8321c5c17)))
    let t25 : NatTree :=
      nd
       (nd
        (nd (lf 0x1392c828194a170a00f942e140182c2024) (lf 0x4146014))
        (nd (lf 0x9cd2901e0f06280380e887007003bca805) (lf 0x7fed340481d462803831b4a40782718a00e)))
       (nd (lf 0) (nd (lf 0x1e4a18050312c5007029286014) (lf 0x3294300a04d58a00e)))
    let t26 : NatTree :=
      nd
       (nd
        (nd (lf 0xca50a8241e4a1504814942a0901f285412) (lf 0x420c480b076285412))
        (nd (lf 0x1a0a190503314320a008286414) (lf 0xf650c828194a19050101cc20481f286414)))
       (nd (nd (lf 0) (lf 0x6b9c81b)) (nd (lf 0x26ac480e009cbc411) (lf 0)))
    let t27 : NatTree :=
      nd
       (nd (nd (lf 0) (lf 0x2c3880f)) (nd (lf 0xffda69050020a2c0c05eb9d020) (lf 0x174ca805)))
       (nd
        (nd (lf 0x3bc9818) (lf 0))
        (nd (lf 0x6a10a8240a2a74068129ca40780b085412) (lf 0xd410a8240e8e5203c171ca407bff699c13)))
    let t28 : NatTree :=
      nd
       (nd
        (nd (lf 0x101cce05809cbe414) (lf 0x407310360b48490500c161007003bc8406))
        (nd (lf 0x9ab128241f127303c0924e60780a49cc0f) (lf 0x17ae750942734b20a024b9d425)))
       (nd
        (nd (lf 0x82212414) (lf 0x60b06060312c520a009cbdc13))
        (nd (lf 0x2c10901c) (lf 0x2208490500e886a12820398411)))
    let t29 : NatTree :=
      nd
       (nd (nd (lf 0x65285421) (lf 0x3ff698822)) (nd (lf 0) (lf 0x3ff58e00e)))
       (nd
        (nd (lf 0x3e24ea10806ba4826) (lf 0x6b9d00d))
        (nd (lf 0xd050a84216dc8408006b908103ffaa5818) (lf 0x6438c0280a2a7303c01de480f803bc8414)))
    let t30 : NatTree :=
      nd
       (nd (nd (lf 0x174c8406) (lf 0x6b9d41e)) (nd (lf 0x1f12750940924ea12809cbc409) (lf 0)))
       (nd (lf 0) (nd (lf 0x7710a00e) (lf 0xffea920982008500702c10a00e)))
    let t31 : NatTree :=
      nd
       (nd
        (nd (lf 0x64b9d818) (lf 0x8418a414))
        (nd (lf 0xe43148281eca15085ffb4c40d81f285421) (lf 0xcc50a8421806280902e0c5012008285421)))
       (nd
        (nd (lf 0x420c4c0c05c189818) (lf 0xea31482815ce58038300c4c0c004109007))
        (nd (lf 0xda72c01c1f4e580380ba6420a004145c17) (lf 0x1dc424040390c4c0c06939600e)))
    nd
     (nd
      (nd (nd (nd t0 t1) (nd t2 t3)) (nd (nd t4 t5) (nd t6 t7)))
      (nd (nd (nd t8 t9) (nd t10 t11)) (nd (nd t12 t13) (nd t14 t15))))
     (nd
      (nd (nd (nd t16 t17) (nd t18 t19)) (nd (nd t20 t21) (nd t22 t23)))
      (nd (nd (nd t24 t25) (nd t26 t27)) (nd (nd t28 t29) (nd t30 t31))))

private def cosmoCert2Bad2 : Bucket4Set where
  depth := 0
  isEmpty := true
  entryBits := 20
  entryMask := 0xfffff
  c1 := 1
  c2 := 1
  s1 := 0
  s2 := 0
  tree :=
    lf 0

private def cosmoCert_2 : CosmoStepCert where
  p0 := cosmoCert2P0
  p1 := cosmoCert2P1
  bad2 := cosmoCert2Bad2

private theorem cosmoCert_2_init :
    cosmoCert_2.p0.contains (packCosmo0 0 0 0) = true := rfl

private theorem cosmoCert_2_p0 :
    cosmoCert_2.p0.checkAll (checkP0Entry cosmoDFA_1 cosmoDFA_2 cosmoCert_2) = true := rfl

private theorem cosmoCert_2_p1_c0 :
    checkRange (cosmoCert_2.p1.checkBucket (checkP1Entry cosmoDFA_1 cosmoDFA_2 cosmoCert_2))
      256 6 0 = true := rfl
private theorem cosmoCert_2_p1_c1 :
    checkRange (cosmoCert_2.p1.checkBucket (checkP1Entry cosmoDFA_1 cosmoDFA_2 cosmoCert_2))
      256 6 64 = true := rfl
private theorem cosmoCert_2_p1_c2 :
    checkRange (cosmoCert_2.p1.checkBucket (checkP1Entry cosmoDFA_1 cosmoDFA_2 cosmoCert_2))
      256 6 128 = true := rfl
private theorem cosmoCert_2_p1_c3 :
    checkRange (cosmoCert_2.p1.checkBucket (checkP1Entry cosmoDFA_1 cosmoDFA_2 cosmoCert_2))
      256 6 192 = true := rfl
private theorem cosmoCert_2_p1 :
    cosmoCert_2.p1.checkAll (checkP1Entry cosmoDFA_1 cosmoDFA_2 cosmoCert_2) = true := by
  apply Bucket4Set.checkAll_of_checkRange
  have h_0_0 := checkRange_of_halves cosmoCert_2_p1_c0 cosmoCert_2_p1_c1
  have h_0_1 := checkRange_of_halves cosmoCert_2_p1_c2 cosmoCert_2_p1_c3
  exact checkRange_of_halves h_0_0 h_0_1

private theorem cosmoCert_2_p2 :
    cosmoCert_2.bad2.checkAll (checkP2Entry cosmoDFA_1 cosmoCert_2) = true := rfl

private theorem cosmoCert_2_check :
    cosmoCert_2.check cosmoDFA_1 cosmoDFA_2 = true :=
  CosmoStepCert.check_of_parts cosmoCert_2_init cosmoCert_2_p0
    cosmoCert_2_p1 cosmoCert_2_p2

/-- Day-2 inclusion step: every atomic factor of `audioactive u` for
`u ∈ cosmoDFA_1` (`u ∈ DayOne`) is accepted by `cosmoDFA_2`. -/
theorem cosmoStep_2_sound (u v : List Sym)
    (hu : cosmoDFA_1.acceptsNat (u.map fun a ↦ a.toFin.val) = true)
    (hu_day : u ∈ DayOne) (hv : IsAtomicFactor v (audioactive u)) :
    cosmoDFA_2.acceptsNat (v.map fun a ↦ a.toFin.val) = true :=
  CosmoStepCert.sound cosmoDFA_1 cosmoDFA_2 cosmoCert_2 cosmoCert_2_check
    rfl (by decide) (by decide) rfl (by decide) (by decide) (by decide)
    u v hu hu_day hv

end

end Papers.arxiv_2409_20341
