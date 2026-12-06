module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Hilgart, Volker Ziegler, "On the
   unique solvability of the simultaneous Pell equations $x^2-ay^2 = 1$ and $z^2-bx^2 = 1$",
   arXiv:2406.06191 (v1), https://arxiv.org/abs/2406.06191v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2406_06191.CertDefs

/-!
# Algorithm 1 Kernel-Checked Certificate Part 09 (`1410 ≤ b ≤ 1665`)

Kernel-verified (`by decide`, zero `native_decide`) Algorithm 1 range-search certificates for
`1410 ≤ b ≤ 1665`.
-/

@[expose] public section

namespace Papers.arxiv_2406_06191

private def certChunk_022 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 1410 (packHex 0 [
                0x600000000000057bea,
                0xc42f876cb560c08d15313a1888148f5090a0000000000000,
                0x50a4ca7082440922deda260dc0b58039728e105adac9b55,
                0xf8dd9b8263802a0005040a0c00f00a106d1da02c8ab80003,
                0x804060025b074d176eace1dd8106000c2771b2f6abb301ca]))
              (.leaf 1411 (packHex 0 [
                0x200000,
                0xc100703f1abcfc93e049c6b0d60e5c086b608020,
                0x1941b8dfcd5a07f58c00011e182008ce42d3584f3050028])))
            (.node
              (.leaf 1412 (packHex 0 [
                0x400000,
                0x1bf47d689d9eb41bac89b143e720c323843d560a040,
                0x46e99362d81fe9260c00032e204000283603e0942f47626]))
              (.leaf 1413 (packHex 0 [
                0x3ca470,
                0xa524ae054d1d612012c0034e8304000507f11fb9d91720ac]))))
          (.node
            (.node
              (.leaf 1414 (packHex 0 [
                0x1aa4e7,
                0x64e8298216fc866018a0053523010002c473960107ad34fa]))
              (.leaf 1415 (packHex 0 [
                0x200000,
                0xb25d915c894b54399740305a04500122d87020,
                0xfad8ff1198c82c9f80000681820004f154519e809fa4ec])))
            (.node
              (.leaf 1416 (packHex 0 [
                0x3000000000000058f07d44cb23ba5edbc,
                0x290b0a60a1c04b348804006b604b5cf77643e68400b8000f,
                0x504000e7408954119cb694c10300023433fa51962003ce]))
              (.leaf 1417 (packHex 0 [
                0x10000000000006e9eb1df2860,
                0xd16215f6598389b0c1a0a0d444820003b9d49ae6c148127c])))))
        (.node
          (.node
            (.node
              (.leaf 1418 (packHex 0 [
                0x400000,
                0x2c2ec6206e5093dbadf7c14271721eec1e3d149040,
                0x311c5957dcaf8fae8c00021e204008f4cbb0054576804de]))
              (.leaf 1419 (packHex 0 [
                0x80000000000000,
                0x209c09f12065ad53b551e9618819580db1c100c35a14275d,
                0x2e6a08ece300350007708c08003e3172618331b222d80002,
                0x4304002fda9cd52b121236040840003fe66e8fd0954c1c0])))
            (.node
              (.leaf 1420 (packHex 0 [
                0x300000000000043092acf12118aad70cc,
                0x678d12416301161f090405cdb013f6c2abe6e19401380023,
                0xdc502000eab618b78cf904704103000520a97b8263ed3132]))
              (.leaf 1421 (packHex 0 [
                0x80000000000000,
                0x75d9330587b65d1df0ed5fe1501480099ef100c03cb08ad4,
                0x1e790de61c802d8005b58c0800ec8e954131f47297e80001,
                0xb030400092afc94e27dd92e6808400044c02455451d84942]))))
          (.node
            (.node
              (.leaf 1422 (packHex 0 [
                0x200000,
                0x7017c18edd86f78f3e00e309208800383448020,
                0x151ef82bf248ec2b9c0000b818200039b8de66080147402]))
              (.leaf 1423 0x33aef8f38f756566e))
            (.node
              (.leaf 1424 (packHex 0 [
                0x300000000000003c225894996023aed8d,
                0x85450dc0f0809193080400f9d87fee89bb0024c000f00017,
                0x48502000b45a202139ade7994103000727cc8ba39205f4da]))
              (.leaf 1425 (packHex 0 [
                0x800,
                0x39453067442ba0e1cf6d23f0719623182558c49,
                0xe00000000000004b50bf4fa15d3d886cde94616416680b2,
                0x211018000000000000000ce80e8d4b9bec4c58054c1380e4,
                0x35191c2814c10abe25897d5d0bd00490007ea142000f98,
                0x985a87c0b39f0500009688100054bfc69e006d66e5380000,
                0xb430800456bac7d2e16504c9408800043b26af788e83a5c0]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 1426 (packHex 0 [
                0x523411e59a6c31ae6b9cc032000a9f86020,
                0xd047ccd0f1168d77c000050182000757507773c16fbb26]))
              (.leaf 1427 (packHex 0 [
                0x200000,
                0xbdde5ee1d87d16059298c2f7b2003094402fdca020,
                0x19a1376d2d792cc5000031620200021f2d75b439078dd6])))
            (.node
              (.leaf 1428 (packHex 0 [
                0x50,
                0x99800ae91ae9b2f12747771914419b01634fc,
                0x9095ccd06178aa59c48134c0b808c8025810e0c00d2b6964,
                0x47ba44ecc80180001fa8a0c002df96fcedea6226f700000,
                0xd43060008d5f6f064634596ec0850002eb78468327399f06]))
              (.leaf 1429 (packHex 0 [
                0x653e7e,
                0x2865736a942ec14010400299430900022fe6881ffd8aac2e]))))
          (.node
            (.node
              (.leaf 1430 (packHex 0 [
                0x80000000000001,
                0x28a4ab6e1d47239755db5e1901a300e746900c2a96250cf,
                0xa64cb48ded00368007be8c080056acd622e1741a2e980002,
                0x10304000584db5406a2fc0fcc0840003696a0c6fcf6f4552]))
              (.leaf 1431 (packHex 0 [
                0x6000000000017161c6,
                0xc5db82f81db191f4c231fe30603fbeb4a0a0000000000000,
                0x2f47ddb5dba2fe725fffcb61481400093711010bfc95891d,
                0x94e12ddd960042000aa80c0c02aaf94fb50a946b1b480006,
                0x284060023621e15145a1f350010600038cface3485b02182])))
            (.node
              (.leaf 1432 (packHex 0 [
                0x10084a,
                0x56916585808738a00620008382810002de98248aba3218fc]))
              (.leaf 1433 (packHex 0 [
                0x1000000000004795dfb5f03eb,
                0x43d97df059458df13fe17331e4820002c890eaa70a226844])))))
        (.node
          (.node
            (.node
              (.leaf 1434 (packHex 0 [
                0x1000c1,
                0x94f30485bcfa0600620008382810008a31eede0658d30e8]))
              (.leaf 1435 (packHex 0 [
                0x30000000000007851516b1d2cd78cc7d7,
                0x60e912a16c41227f890424134631f976e5d418e401400024,
                0xe4502000b994fd54e7a3ef0dc1030002fa691080e2bb6972])))
            (.node
              (.leaf 1436 (packHex 0 [
                0x6000000000000067f9c3ecee9f0cc2930,
                0x27a70a60a2004b5c0808007d56c5319362d1bee000b8000f,
                0x508003182e5a8a193b80c8c107000592a1b58a6c6c8fe6]))
              (.leaf 1437 (packHex 0 [
                0x30000000000000001c619d,
                0x692704aafe28e39015c0043663040005d6b133aa9adaf4e6]))))
          (.node
            (.node
              (.leaf 1438 (packHex 0 [
                0x10dfa3,
                0xc7566cdcdf2f10a00f20024e2301000902f12adb0ca8e938]))
              (.leaf 1439 (packHex 0 [
                0x8000000000012107634e9e3e,
                0x36cb76829cb38b00e620d6780481000ef4b5884b091841ca])))
            (.node
              (.leaf 1440 (packHex 0 [
                0xc000000000002636f4,
                0x714f2665f030d1af98312e175012e2389140000000000000,
                0x15c9821d43dd8f2afa97ea0d40ae00357c8e200ef79e83e,
                0xe956b59df800288004bb8a1c0392e324277a30e931700003,
                0x5840e00626cae1d489139612010d001199280b3f6961e858]))
              (.leaf 1441 0x6652a3e1a292fd036))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 1442 (packHex 0 [
                0xc0000000000e0d89fd7f7cef7fe52d44164c24486,
                0xb38973e7941400000000000006ffe9d4a3d825be4b8af5ec,
                0x2c02b90153ef20225843300c4fad3792b74008d0017e0181,
                0x80193283fb4a9d85c2670000d6880c002862efa21291d031,
                0x98206001a952fb5353fd54384086000e7a49f77515da1066]))
              (.leaf 1443 (packHex 0 [
                0xb00000000006f92,
                0xbb6f382df517494e8d6f21833d047750ca140000000000,
                0x771b17d0031e2e4e2238a2c0e2402b9021bdc9224000000,
                0x42c0068492ad367f9fb13ac26824a00feeb204000,
                0x19afbbbde1863a970793182901ec00785e38,
                0x710e9f077605abaddebfa00ce001c6a306002da307289d33,
                0x867d3c00560006b428600279f59af76f7249cdc0000ca103,
                0x983c32e2514570d5b00001786180369040eafc8efceb8,
                0xc820c000cee8f4ccb95522e4c08b000209fbaa36d0ab82de])))
            (.node
              (.leaf 1444 0)
              (.leaf 1445 (packHex 0 [
                0xa000000000000583ea,
                0x1f7c805a2c8ca24af2712015cc10e2e49100000000000000,
                0x596b34ff9f40aa4f2c9560a407b001e1d0e18008abae83,
                0xa2a56fba2500158001ad8a180057c99ba66453093eb80000,
                0xbc30c0012be8cb1526e88412008b0002a2c9b24955ff6bde]))))
          (.node
            (.node
              (.leaf 1446 (packHex 0 [
                0x60000000000210adf9,
                0x8156f10c84d7fba3b522635ac4bcbf8a0a0000000000000,
                0x629af4608b877b70df8bd5a16015c80aa481010bbfabf3bb,
                0xaf80f5e42e8046800bf40c0c013b6c4fb6a016c87f280006,
                0xb4406001bc691438356a3bdbc10600027cea184f087fbb56]))
              (.leaf 1447 (packHex 0 [
                0x800000000000007c68b5ba93,
                0x2d5970554eac85b05bc02e6184010126d20dbfefc755ac32])))
            (.node
              (.leaf 1448 (packHex 0 [
                0xc000000000000d4aa1,
                0x8740ecbb54dae56e377130176012f8949140000000000000,
                0x7a2569d13de0f04f9d12ba0d40ae8035af0e201da6e9ba7,
                0xd52aa0ef6180288004bf0a1c00388d3d0d27a81605380003,
                0x5840e00129960e6ea0192e25c10d000904d38a87793c38be]))
              (.leaf 1449 (packHex 0 [
                0x200000,
                0x290c9251ad56592e7b69b530ba0bdc061fb48020,
                0x1818d8f789578131d00000f418200033caa748a81599d66])))))
        (.node
          (.node
            (.node
              (.leaf 1450 (packHex 0 [
                0x2198cd,
                0xe3d144deb1794720112002d843030003775cbbec581078be]))
              (.leaf 1451 (packHex 0 [
                0x800000000000004eab4faf15,
                0xe19c0ff83d5284a045801d2d240100026a09e2c8f97ea5c2])))
            (.node
              (.leaf 1452 (packHex 0 [
                0x60000000000000089b2e13baf8b8f3a78,
                0x703f0a80a3004c0f0808009c6482f8acbff211b000b8000f,
                0x14508004a2f79fbf9d4663370107003e3d3d8a60954dd212]))
              (.leaf 1453 0x200025af3a8c9a5bcb48e)))
          (.node
            (.node
              (.leaf 1454 (packHex 0 [
                0x10091f,
                0x855aecac6eebca0070000a76281000d932931630eb21332]))
              (.leaf 1455 (packHex 0 [
                0x80000000000009,
                0xa5b3a726014bfb2c83119e22c29981f372120d2038d7b89,
                0x7959ce1026004d000dc98c08004efe78ae2e2370d6480003,
                0x84040008d6a5e8323aa085a00840003719da0952f395132])))
            (.node
              (.leaf 1456 (packHex 0 [
                0x4a4996be653cc366c0ad4025c006b,
                0x10602000b3bde3a5b706d001810200029b536b3ff49d24ba]))
              (.leaf 1457 (packHex 0 [
                0x103342,
                0x8da319c097a58a400ce001c44301000488ec7bb73dbb3c12]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 1458 (packHex 0 [
                0x10ea5d,
                0xf0ceb29b117f86a0112002d783010003362c31e73efbdf52]))
              (.leaf 1459 0x25c9e9870a513bce36))
            (.node
              (.leaf 1460 (packHex 0 [
                0x400000,
                0x5e3ee17d860b47d80634905c04700131a07060,
                0x323ab408dc94dc9a62400006a18500105ac334a4ff42dcea]))
              (.leaf 1461 0x200021470b36e9f51bc6a)))
          (.node
            (.node
              (.leaf 1462 (packHex 0 [
                0x50000000000004dc03,
                0xc0106f7e31650a38eaf11614c00f8d4c9080000000000000,
                0x7275e4023108b3f94a5f20a0076801c2e8e0c0042a7cdc,
                0x7043c87fd680150001988a0c0283bcffcd63ef58d5100000,
                0xb8306000fe51b971a31b2ab8c08500169e3696dc6bbb8ece]))
              (.leaf 1463 (packHex 0 [
                0x800,
                0x6785b27633ea1166d6c3ad81d19a23c02682e09,
                0xe0000000000000c6a468657fd9dd97a4d582216816c00b6,
                0xe110180000000000000011f3c8f0995de69a0a67ec1400e7,
                0x36471c281c40b5547b326d19bd7004900080e142001c4e,
                0x252cb63260280e00009888100037e3a337ebc2e2d7680000,
                0xb43080028ff83f3d50d201b880880012b9b0c9fdbb33c0d4])))
            (.node
              (.leaf 1464 (packHex 0 [
                0x3000000000000441359390bba71707fe4,
                0x2311c15741071f89040a26323092674d35b5cc01300022,
                0x80502003bc1ed804a18a963541030002c14412fed06fe250]))
              (.leaf 1465 0x100345fb7123f6422a98a))))
        (.node
          (.node
            (.node
              (.leaf 1466 (packHex 0 [
                0x100000000000000344a9d2cc5,
                0xc7345372670b84e04ac020f16402000220676a63b55d83f6]))
              (.leaf 1467 (packHex 0 [
                0x200000,
                0x3a6c85eb1faed5719386eb07a0698024d247020,
                0x13affc1d80a046d020000094182000f08e5263d34a4b8ac])))
            (.node
              (.leaf 1468 0x100022abc97ecf9e32ef8)
              (.leaf 1469 (packHex 0 [
                0x90000000000002cf0de1994bbdf253955,
                0xe96b10813480dc34880c01abf49c440262c3e5bc011c001e,
                0xa050a001d512db5b1d0f1c93810a0003c1e7fe0c2dc68b96]))))
          (.node
            (.node
              (.leaf 1470 (packHex 0 [
                0x500000000003a3196f,
                0x64718ad397b123efc171bc27dc2e29409080000000000000,
                0x14b3d4d87fa5818990cf4a0ec0c78043480e0c0aa39a1ad,
                0x22a613c1bd001f0003108a08002cda1325fc979ae2880001,
                0x1c304000b7a4c99efcfe3fccc0850005426bb720cc9c8454]))
              (.leaf 1471 0x3b4eabbca54791a92))
            (.node
              (.leaf 1472 (packHex 0 [
                0x6000000000000e17a4,
                0x190185bc0680407231c428c82ff2d490a0000000000000,
                0x15aa24a9d0aebb8686551e21281150074341010366750344,
                0x9421a4f45e803a8008cd0c0c0017b4b657db58f4af480005,
                0x544060016c2722c758e01f010106000e17abac6d05227982]))
              (.leaf 1473 (packHex 0 [
                0x101ed0,
                0x99a1fe3645c483200a800143628100082977f4047dfe6026])))))))

/-- Kernel-checked Algorithm 1 certificate for `1410 ≤ b ≤ 1473`. -/
theorem certChunk_022_ok : ∃ node : CertNode, verifyNode node 1410 1473 = true :=
  ⟨certChunk_022, by decide⟩

private def certChunk_023 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 1474 (packHex 0 [
                0x80000000000000a0488c890f,
                0xea7216ce43d385004d2022aaa4010002861e95a615c4127e]))
              (.leaf 1475 (packHex 0 [
                0x30000000000001233f9ace8c679640ca0,
                0x76970e810140a29c4804018899ddc9d5a801c0f800fc0019,
                0x4502000057f1fd7f2a4842f41030002c0c2f691c415af22])))
            (.node
              (.leaf 1476 (packHex 0 [
                0x4c04b2b1214063042a94c02ec0097,
                0xd4602000100c6e28ffc975c4c1020004232fa02dce1a9188]))
              (.leaf 1477 0x20002082a3ed8bde7783a)))
          (.node
            (.node
              (.leaf 1478 (packHex 0 [
                0x6000000000000003e5d57fe274553,
                0xba4167c60ec0cb0045478e0800445ed57ba22d8f1fd80008,
                0xec404000c5a7d101c579666441030003b15b9be22765c6e2]))
              (.leaf 1479 (packHex 0 [
                0x56be2c70094a3e299fc2002400062,
                0xb8602000b43e89e923c40a81410200024165848e23b274ee])))
            (.node
              (.leaf 1480 (packHex 0 [
                0x600000000000000a6a2104e7d3db5c1f1,
                0x55cf098090003ddd88080028d5232f94c6030e2400ac000d,
                0x20508001ee459f4b8ec65e954107000267eedc1bd77ac65e]))
              (.leaf 1481 0x10002b1fa8c14ec3e43e2))))
        (.node
          (.node
            (.node
              (.leaf 1482 (packHex 0 [
                0x120000000000013b92bd49d2a54,
                0x1d88280c6c630041304202a92200000000000000fb693cf8,
                0x6befa84700d0bc2e82f9018a162038000000000000003fc,
                0xb349a1c3ff90bd5fff82d022c00930c386637ee79e46da20,
                0x2dad4600ca001b6e30500291d063bc1700ba9ec00028f102,
                0x803b3115015a1433f18500003d061400c36a6ffbfa5c3edf,
                0xf820a0005d1f72d717c2c210808900046f2cbc8b7642d3a2]))
              (.leaf 1483 0x27d128832eb777f1e))
            (.node
              (.leaf 1484 (packHex 0 [
                0x1400000000000013a2137191207bb72e8eb09c,
                0x31033001ba682022b21a9803414aba4497f00a0001d73181,
                0x80037bd83c89b16760ef0000fa880c0084610c064a27094f,
                0xc02060010f6c59d1fba114b20085000441890b1b6dbbd130]))
              (.leaf 1485 (packHex 0 [
                0x600000000000877d2b,
                0x246fcab708192bdcfbf1aa25b42a136090a0000000000000,
                0x17e2602ad21be30b65e372211c1038068308e103cd703495,
                0xd304bda50580378008100c0c00421ccd2b659efcdfb00004,
                0xfc4060028f94e6393cf0a8d0c106001d928641c4deff0740]))))
          (.node
            (.node
              (.leaf 1486 (packHex 0 [
                0x200000,
                0x278481f1f2c4e2804720d056040c0105287020,
                0x161615f1dd0b4b2b5400006218200033619d2b1b419e10a]))
              (.leaf 1487 (packHex 0 [
                0x53c6885f549142728207c02d80091,
                0xe46020051bc21144c056d02701020006be9dfa4053819438])))
            (.node
              (.leaf 1488 (packHex 0 [
                0x80000000000000,
                0xea24267721fe2bc6a0b72f617c18400cb72900c2efd3afeb,
                0xc25e6257a980338007060c080006b4fc50ca792da1700001,
                0xf0304000157b72fd340ded1b4084000ca7fb176ad3ab57aa]))
              (.leaf 1489 (packHex 0 [
                0x100000000000000b7d5cd9b47,
                0x23a804c8b52984503ec0189f8382000946e430eeedadeb00]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 1490 (packHex 0 [
                0x80000000000432f39d35561e90d223c96,
                0x34bb21833c04753f0a0c000000000000002054bec7166fea,
                0x5403f08e0c0098802b0d8e10008c9f3f555473500df00006,
                0x7c4080031503f92fa771564f408800054845f8a248c63198]))
              (.leaf 1491 (packHex 0 [
                0x400000000000cde178aef67deaa46cc8a,
                0xea4f1fe303c3f6eaca06000000000000001910b4f5115b52,
                0x77df28660bc09100276d0e08001c863c4940adb68ea00006,
                0x20404000222407956c456673c0840003ff5fac5ae18440c6])))
            (.node
              (.leaf 1492 (packHex 0 [
                0x400000,
                0x2141d0fff0dfe25fe9265f07406100201a47060,
                0x113f0de7f8aa8e156d400008a185000444e7792cd971f1e6]))
              (.leaf 1493 (packHex 0 [
                0x3000000000008429fb56915c0,
                0x6ab595ecbf68e614f2191306486002aef5660594ecb4816]))))
          (.node
            (.node
              (.leaf 1494 (packHex 0 [
                0x200000,
                0x7275f6b62835cad4782c3647138186c146a6c9020,
                0x75fb7f1b0bece194cc0001bc202000f13f9df753c6f316e]))
              (.leaf 1495 (packHex 0 [
                0x90000000000912d432234539b4dc24,
                0xdcffdd528c441870b078a100000000000018cc96303c1686,
                0x505eecf46762542dd024add921c0000000000000539cfa4a,
                0xa49e5ef2d2ec2bc2201ed00bf041c33eaf84b0b2c4a7f93e,
                0x2f00a5001f16182800595250f8ee9ea4c97003700050f142,
                0x80106d57bd0f4f914e85000069081400be625dcb925a2815,
                0x3820a0062383a8972e0a0e9d40890019beb8d0168ef71052])))
            (.node
              (.leaf 1496 (packHex 0 [
                0x50000000000008f3f2,
                0x7aaa339d6f2c35c6cc7140194c15a5e89080000000000000,
                0x1ff291bc602e30f620c9860b408a8024b10e0c0094bc642,
                0x92f8e118b380178001f18a080006b539681949c3f9180000,
                0xd0306000467d5afe7d8813e2408500025b7a652294cae85a]))
              (.leaf 1497 (packHex 0 [
                0x12d3d7,
                0x1da1bc0eb8123d60102002916301035e4868db96ad880790])))))
        (.node
          (.node
            (.node
              (.leaf 1498 (packHex 0 [
                0x1004fd,
                0x4bdbbe59ee12aa8006e0009f828100020b6b66ef84a918ee]))
              (.leaf 1499 0x822a17f0628ec522a))
            (.node
              (.leaf 1500 (packHex 0 [
                0x400000,
                0xcee333a8e49b5988ee7e4970d60e700880388040,
                0x2fb4f272664f50840c00011e1840003849a7bcb129cee26]))
              (.leaf 1501 0x20002656e6ef241aaabba)))
          (.node
            (.node
              (.leaf 1502 (packHex 0 [
                0x200000,
                0x5b222669d558c07484ed7fd1d1c028582f16a49020,
                0xd5861d1c4837d3c300002a22020002a80ce579a954720e]))
              (.leaf 1503 (packHex 0 [
                0x40000000000096f51d5dc02562bd64e8a,
                0x1bc51c8296c3132cc906000000000000001f571715379570,
                0xdf55577e0ac0810020930e080007a64ae600ca07b3d00005,
                0x644040008b7ce7c3ade986dec08400237829cbc6dd56fc7a])))
            (.node
              (.leaf 1504 (packHex 0 [
                0x300000000000a37a87cc5ed62c56119ff,
                0x1e7f19c23d426a5bc9040fb2ac5a02f9aaabc2b401b0003c,
                0xe46020006d0d1b1dd4be3ca9c10300021496b37f3b8f7cbe]))
              (.leaf 1505 (packHex 0 [
                0x400,
                0x231fa88567b20b0a21d7e035c00bfac6020,
                0xd065c867434103de000005418200022d45b6e6d758cc9a])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 1506 (packHex 0 [
                0x20,
                0x111a23104dd91c34e000049c20100023ddfad6eb1ea49a4]))
              (.leaf 1507 (packHex 0 [
                0x5c6c724c500a1172f5e2402580069,
                0x906020009d0e8f2e010440cbc10200021d5925ea73c94a16])))
            (.node
              (.leaf 1508 (packHex 0 [
                0xe000000000003ad3b86b817d59e4e0a3c310222828e01e5,
                0x8192180000000000000079087f459adce789ec2f341c817e,
                0x7d3f1c2934627bca809b9ad52dd00700010271820011c2,
                0x7d55f9e330211400010a8810002ee720e788decf1e080001,
                0x103080058c0cccc74a4c929dc087000378eede3f54922ec2]))
              (.leaf 1509 (packHex 0 [
                0x600000,
                0x24d37a152eb1cca6e858b907a0694024c487080,
                0x6ffe5258ceed6ec2e40000941870005d42e1d65e9679ef8]))))
          (.node
            (.node
              (.leaf 1510 (packHex 0 [
                0x10008d,
                0x6c17124a97ff444005400065c28100060fd080009a7a887e]))
              (.leaf 1511 (packHex 0 [
                0x800000000000003bf6bcb371,
                0xcb9235ce20c84c047a01ea68401000627f43415e15c91f0])))
            (.node
              (.leaf 1512 (packHex 0 [
                0x80000000000000,
                0x275906a2db4aeb51f1c5a3a13812a0082f2100c131a8742e,
                0xf0ffefe98f802a00050b0a0800d61f02206b8eee1b100001,
                0x8c30400073c9eb3de133a6dfc0840005b6d66d38b49fb102]))
              (.leaf 1513 (packHex 0 [
                0x20,
                0xbb69544be62d2818000416201000694266753c413be6e])))))
        (.node
          (.node
            (.node
              (.leaf 1514 (packHex 0 [
                0x10000000000000007cce962a6,
                0x44e4bf134cab83902fe00fad438200029439eaa93c28c41a]))
              (.leaf 1515 (packHex 0 [
                0x380000000009f76696d285,
                0x5fba2639831256892b1e442e4ba050600000000000006e9e,
                0xe8f5577f78ada1aef970de0f280938e880a0000000000000,
                0x77e384d5be6a8ee8fb6660a4079801d648e10023f63dbd,
                0x293a80d127001e0002ed8a0c004d31c13f19ae31bf000002,
                0x5430800d4b4f44a88fcd313541070004717331f23e01913a])))
            (.node
              (.leaf 1516 0x10004170452773d873aae)
              (.leaf 1517 (packHex 0 [
                0x18000000000001e,
                0xa0134718dd316b0d33c3562783160298bd1225fcf85ba0a,
                0xb85ace7c57805780110e0c1c0129b24d97699f99e2e80003,
                0x8040e00591aa7bd526db6903c08d0002e4a9223f74c00666]))))
          (.node
            (.node
              (.leaf 1518 (packHex 0 [
                0x60000000000022fb0a,
                0x5034d088233f6af3f1919422e024f34090a0000000000000,
                0xf0ea85988305bda1ca6cea1100f3005d718e1018d3bae2b,
                0xf501445db780350007628c0c005def805631a1f551880004,
                0xa84060087610324ab6b579828106000206577851c504e57e]))
              (.leaf 1519 (packHex 0 [
                0xc00000000002202a73d78b82f1064f956dd164787,
                0x180a65df941400000000000003ac320ee49741fbde8a51d4,
                0x2d82da016f802021cc0653ec15bb23b3773009200195e181,
                0x8045d7cf380688fd1c7f0000e0080c00b2ec46e6b8d0d626,
                0x7820600031810ca48a17ace8c086001426462b9c84fdc4ae])))
            (.node
              (.leaf 1520 (packHex 0 [
                0xb000000000018a3a10503afc84e35ca1ab31322c36944de,
                0xc14a140000000000022705bad783e4fbe12567184e2542da,
                0x8247a0922400000000000008f45beb983d1ed78c57c33428,
                0x26301113520449dc0c3edc909f87d12e02b01fe007fe438,
                0x72151defedfb0e2629f6600d6001dee30704c004a7a768c5,
                0xc75b02005800070028600a8155de8f7a3e548a60000d1103,
                0xcb9c75167551d043000001886180075466a6d564922ca,
                0x8820c00069a48bb5c60daf80c08b000772eec47349bf6ff2]))
              (.leaf 1521 0)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 1522 (packHex 0 [
                0xa000000000000a3fb0,
                0x813dec1c09ede1ccbb12a16d81241209100000000000000,
                0x75c5aa48ddd2191f31bb60ac07f801ffe8e18009ead659,
                0xbc858033ea80160001c08a180016abb71dcd6bbe6e200000,
                0xc430c0028b2c6ddf7ca0beb0408b000230c75a962fbd6394]))
              (.leaf 1523 (packHex 0 [
                0x6000000000017d0cd5,
                0x86d4396c03cb794838523c38d4535db4a0a0000000000000,
                0xb7469f88261bbf2e799674e16c16d80b8129012ec8770ca8,
                0x3616b07e9e8049800cb30c0c001e1e25dbaec12988e80007,
                0x406005f79308feba72739201060007ced5dfd1c71ae2fa])))
            (.node
              (.leaf 1524 (packHex 0 [
                0x6000000000009ce4b7,
                0xe3e6158d7ca2ab14d4f19422f425126490a0000000000000,
                0x71377377c4fbe077642cae1100f3805db08e1020ab77ad3,
                0xff1032a4d200350007660c0c0002ca289179189b09080004,
                0xac40600254ca91729fb0a7d44106000d21f51faf06a95466]))
              (.leaf 1525 (packHex 0 [
                0xc00000,
                0x155659a5d2d40593cf30f8de313c18c014dd4490e0,
                0x5199bc3debc46454c80001c020d001508b5ed8386574976]))))
          (.node
            (.node
              (.leaf 1526 (packHex 0 [
                0x200000,
                0x785d5621a4775b031124b508c07e8031e9c7020,
                0x3f6df8db2793a9aec0000ac182000a8fded9755d0982fe]))
              (.leaf 1527 (packHex 0 [
                0x380000000002d142c282dc,
                0xbcf0df4aba3e3992c1e682ea98050600000000000001f94,
                0x75df2c3e50bedcbcaed0de0f3809487c80a0000000000000,
                0xc7409a0fec8f96fb188960a407a001d8c8e1002d8119eb,
                0xee8f8bca0a001e8002f00a0c00181fdcd6cfd0b4d2080002,
                0x54306003ccfcedb3bc75639bc107001358faeba498010636])))
            (.node
              (.leaf 1528 (packHex 0 [
                0x100170,
                0x829933528c67e8600600007f4281000250b21dca05fb77be]))
              (.leaf 1529 (packHex 0 [
                0x13bdff,
                0xed6d3f18cf314aa0146003c66301000286194bea8cd835d4])))))
        (.node
          (.node
            (.node
              (.leaf 1530 (packHex 0 [
                0x30000000000000067a96ea9d1258d6ce3,
                0x8a709e095c0421f080400298431c019c881fa4800b0000d,
                0xb4504001bb3e3aa553a53c84c10300362a37fb15c8b8ab64]))
              (.leaf 1531 0x516e36cb33c87a842))
            (.node
              (.leaf 1532 (packHex 0 [
                0x400000,
                0xd9e2387374edaf5c14aab630f211200b4bdc8040,
                0x2b69174abedd6b403800014a18400030681fc2fad6798b6]))
              (.leaf 1533 (packHex 0 [
                0x600000,
                0x62c06391a07b026ba3722707a06a40254107080,
                0x30a7967d5ce5c7a0c400009418700047df44acf70736f00]))))
          (.node
            (.node
              (.leaf 1534 (packHex 0 [
                0xe000000000001c7ca2a30bdd0ebc58379292622c29501ed,
                0xe0901800000000000001521c40dcb6000018bfd22c1c8182,
                0x7f0b1c295c0d259b1ca3f4b0abb00700010571820006a8,
                0xdc2a906b8f97d100010d081000145038a4ba2d8046980001,
                0x1430800033fec57d00b0fcd6c0870007126ad75af5809556]))
              (.leaf 1535 (packHex 0 [
                0x30000000000011b52c01647722d4031ef,
                0x7ebf1541b7018c400904084b11685d253d8d25400168002d,
                0x34502000fcdc3c16522ba40201030002bc6ef7413e815d96])))
            (.node
              (.leaf 1536 (packHex 0 [
                0x400000,
                0xcb0bd2dd73c71d33916bb06e05c001d5647040,
                0x24720d321fe620e73c000084185000c55e3e39fb898d5c2]))
              (.leaf 1537 (packHex 0 [
                0x1006e4,
                0x3443c25591f74b0005200061c2810003fe978a45af193e12])))))))

/-- Kernel-checked Algorithm 1 certificate for `1474 ≤ b ≤ 1537`. -/
theorem certChunk_023_ok : ∃ node : CertNode, verifyNode node 1474 1537 = true :=
  ⟨certChunk_023, by decide⟩

private def certChunk_024 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 1538 (packHex 0 [
                0x3000000000000b65e5900f46b52da9979,
                0x944b10e13fc0e9dbc804020a7a70c99e966362a00124001f,
                0xcc504002f22052f5168b30a8010300027f461b7e91910586]))
              (.leaf 1539 (packHex 0 [
                0x200000,
                0x36ea6d4ac419131d6698f05604140109c87020,
                0x122de06e9454315a58000064182001d086d9411f041fc5a])))
            (.node
              (.leaf 1540 (packHex 0 [
                0x4000000000046efba6ac8a6fdc5773002,
                0x53992683f18633ceca06000000000000003131f12c7e4302,
                0xaee73ea60d80b10037140e08002b0ee866c4cd8105680007,
                0xa4404002134fb715156ff0ccc08400345cf866a23d0e41a6]))
              (.leaf 1541 (packHex 0 [
                0x180000000000016262453a727,
                0xcbb4e6373b09876084205523040300035467f3b8a6a1299c]))))
          (.node
            (.node
              (.leaf 1542 (packHex 0 [
                0x30000000000058c5813b7d6986d81fe5a,
                0xc891be28102e8bd49043b1ffec273f39c585ccc01d00044,
                0xd8602002a77d5e655dfd8b3fc10300029e563acd8942a2ea]))
              (.leaf 1543 0x4832cc239e30c5c0e))
            (.node
              (.leaf 1544 (packHex 0 [
                0x60000000000000075a8b6125bc0b8,
                0x611648560e80c20040168e08006a4c103613509a39700008,
                0x74404001705d48ecce3b78bb4083000301e3c610fcb7b796]))
              (.leaf 1545 (packHex 0 [
                0x200000,
                0x68ff4a994aa63899d6335b09208840388747020,
                0x42f6a8c20c1f2a3100000b818200024d5777161fe508e2])))))
        (.node
          (.node
            (.node
              (.leaf 1546 (packHex 0 [
                0x400000,
                0x3323f98e5355619c3ec9fa7b3188219822b5649040,
                0x21f507959c0318c8ec0002422040021bfec0505bffb816c]))
              (.leaf 1547 (packHex 0 [
                0x100000000000004c35291ed895c,
                0xea04bdd16de2602ee8262bf921c000000000000031433d32,
                0xcbdf981edf0b25c2281f700c5a91c34778f1a4ce308ef996,
                0x3000a8001ffc1828040391d346639708bac003800052d142,
                0x800e05b0e116d1d7c07a00006b081400bf09fe64b75e09bb,
                0x6820a004a8c17b1a54f3964c808800021607095720513076])))
            (.node
              (.leaf 1548 (packHex 0 [
                0x400000,
                0xdb2fb2d68dcbf9cfd733705c04700131787040,
                0x1459fac7908f027c00006a1850006d4fecdd085492fe2]))
              (.leaf 1549 0x10003ab4f6cda5c88cbfc)))
          (.node
            (.node
              (.leaf 1550 (packHex 0 [
                0x3000000000004c48a8ab7f8cd174046f7,
                0x7839128169c11f10090400d2a8e0fd59c08ff41c013c0024,
                0x745020013f93d30256ea6701c1030003b040ed7622d8d506]))
              (.leaf 1551 (packHex 0 [
                0x3000000000001f4f303eb3e3d2074c98c,
                0xe7d118220b42131149042e01ee8dc614f1f1b2dc01940036,
                0xec60200151d06c4211e0aa6481030003a3e1a27d7c2fd146])))
            (.node
              (.leaf 1552 (packHex 0 [
                0x200000,
                0x1214e25cbd6a84c58c94370780680023fe47020,
                0x18f176d3853a27e0380000921820002736cf894ee658ca4]))
              (.leaf 1553 (packHex 0 [
                0x1000000000000002a5b91439a,
                0x8cfb9237442984303c80172e238200027d39094c865d3d1a]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 1554 (packHex 0 [
                0x600000000000001c1e60a3d9cf47e,
                0xc6562efe10c0f1005bfc0e0800b63a1a445f0d4db768000a,
                0xc0404000f4d397bf4d40f9f941030002b39112685496cd5c]))
              (.leaf 1555 (packHex 0 [
                0x80000000000000056d79b3d9,
                0x2c6a07f7df2b83902fa00f92c381000a538b9c0c373109ca])))
            (.node
              (.leaf 1556 (packHex 0 [
                0x6000000000018ca8176be324931e608fa,
                0x1fff1ee2e283aefc09089a697ba35b1f7f17b37401fc0050,
                0x8860600053ba59e07185df35c10600023543d50cedcba842]))
              (.leaf 1557 (packHex 0 [
                0x30bfd6,
                0x5c33e72622627fe00e400218c30400189b266c8fb98f80e6]))))
          (.node
            (.node
              (.leaf 1558 (packHex 0 [
                0x20,
                0x1ad7ea37ee22653da00003c6201000cbfb2ef2fc3f3d8c6]))
              (.leaf 1559 (packHex 0 [
                0x8000000000000001837be9a8,
                0x92f340f089de832028000b9be3810002a883ab65f3bebc8c])))
            (.node
              (.leaf 1560 (packHex 0 [
                0x1200000000000ce4cc74c7e0a6c,
                0x33a4fe1349e31843e846aeb1220000000000000101aadf95,
                0x8460db5d2cd47ec30031501a2632038000000000000007f5,
                0xbd9d9642eb9bb7e45d82e023c009ac838609a101fe4912df,
                0xed5a3e00d0001ca03050076d486559f91d03d7e0002a5102,
                0x80170639816a117127e700003e8614003c60c43fec6c7a4b,
                0xd820a000ef1f193e320a99f440890002d216537795dfe072]))
              (.leaf 1561 0x38f40927ef9442232))))
        (.node
          (.node
            (.node
              (.leaf 1562 (packHex 0 [
                0x30000000000035c981dbae5f1a39a168f,
                0x54517e2048207d589040322f1657da83fd22fb401900036,
                0x20602000a36bfea7a23a7b7ac1030004de3753013e4ae1fe]))
              (.leaf 1563 (packHex 0 [
                0x20,
                0x954f6bc57df05c088400042a2010006b6b7a39141c953c6])))
            (.node
              (.leaf 1564 (packHex 0 [
                0x2ca3fc,
                0x4b8d29b1b7c635c01600044ba30200073c26fb6546fdb1de]))
              (.leaf 1565 (packHex 0 [
                0x300000000000007b81067a7bc,
                0x8951ecb860c086d075a0461544070005c541203b22e64c0a]))))
          (.node
            (.node
              (.leaf 1566 (packHex 0 [
                0x200000,
                0xbea6c0a415ddb92d10d3122e722435844b6b34a020,
                0x4475c8e2b8604aa94000352202000f5e056d6eeaf212aa]))
              (.leaf 1567 (packHex 0 [
                0x300000000000168e7ffd7ae1d1c91e2e1,
                0xbbfd1c028642f2c9c904523b9cbba107a4029a8801d00045,
                0x646020002db6268bb29e67a041030003ea75ca7eb1843454])))
            (.node
              (.leaf 1568 (packHex 0 [
                0x100000000000001,
                0xefaf0992c8f953ffa917e61f0236017d8d101b05fef26df,
                0x577a58cefe8044000b3b0c1400465509e14df593a6480002,
                0xa430a0028328a77b751b2e89c089001492756afa83018518]))
              (.leaf 1569 0x33e0ea59a384a4c7c))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 1570 (packHex 0 [
                0x29d72b,
                0x5323b86a61bbc7601ac005f4c3020006066085eaef18f70a]))
              (.leaf 1571 (packHex 0 [
                0x101598,
                0xc211ebcc81bf2cc0094001042281000433f6a90584e8cfb2])))
            (.node
              (.leaf 1572 (packHex 0 [
                0x200000,
                0x135e767d922ca90ecb65bf06e05c001d5dc7020,
                0x21909d9c8c80c9631c0000841820022d419c98c75951796]))
              (.leaf 1573 (packHex 0 [
                0x90000000000004d20a2b4c22db87c9ecd,
                0x5485112145c0f13ac80c07320f83a362b332c9ec01280020,
                0x6c50a000fb8fee9c2ffac50fc10a0003529c09f7b26616b4]))))
          (.node
            (.node
              (.leaf 1574 (packHex 0 [
                0x800000000000000640c7f03a,
                0x4bfd4ea17e1383502b000d2563810032b2c43a75524ca72c]))
              (.leaf 1575 (packHex 0 [
                0x14000000000001b057c8b24dbe0d0ef19c4dbc,
                0x3783c9024cbb2026e1f40ea6dc05f31017a00b80024f0181,
                0x8056f6b192fb9fac3499000128880c002d40ac9f8619b191,
                0x58206000aa91e98f5932ed4e408500180c4af4a37f0c499a])))
            (.node
              (.leaf 1576 (packHex 0 [
                0x100000000000002be6ff3535d,
                0x25155c7bf5c786606c603d29640200045c4bb6c5963b10c4]))
              (.leaf 1577 (packHex 0 [
                0x10000000000000003b95b4,
                0x93ed26315584559016200459a301000e55eae151aefe7716])))))
        (.node
          (.node
            (.node
              (.leaf 1578 (packHex 0 [
                0x3000000000000828ae8a1b7f0b77f7f6b,
                0x7d150d00dd407e9bc8040051037130916885bff400e40015,
                0x185040012eff626da6bf2adf810300029d7397919bdcf662]))
              (.leaf 1579 0x35480377fabca97d6))
            (.node
              (.leaf 1580 (packHex 0 [
                0x800,
                0x4fd1c18cc0f89f4db2984283f1aa25bc2a20b09,
                0xe00000000000004ce9a29cdddd4136643319a17417d00c5,
                0x811018000000000000001cada45653d8ed18ec864c1480f0,
                0x39df1c280645469ad7b9ec9a533004c00087a142000768,
                0xc4a79245b79cc100009e881000f3e40a4c1f69deb0900000,
                0xb830800242e4c442d90fa081c08800281e4a7eb2a5b16306]))
              (.leaf 1581 (packHex 0 [
                0x600000,
                0x7005e97ed19c62f50d5ba590bc0bfc063be48080,
                0x2d112ea28254e50a000000f41870005167fd677dc9dedee]))))
          (.node
            (.node
              (.leaf 1582 (packHex 0 [
                0x4f728750365ab4dc51d6802ec0098,
                0x6c6020010e5d2b3ec9ce236e41020002e551db1cf9f3c3e6]))
              (.leaf 1583 (packHex 0 [
                0x1339bb,
                0x8c86774b71e5c8e015600419e30100037c610527dd490eaa])))
            (.node
              (.leaf 1584 (packHex 0 [
                0x800,
                0x14c3eb6c5b6367e32fb65a57d722836044c9b88a,
                0xe0000000000002dd3b1b35402c10f2e00819e1d420a014d,
                0x4490180000000000000038ddafc4e3ae2971d0790c18813b,
                0x5a9d1c2832fe16781ad9cda64c2005f000c511420004fb,
                0x326fd4fec861a60000d60810005a07855ca9559d89080000,
                0xe83080003c06d8786c7ffd75c0880002b3509b78e7e796b2]))
              (.leaf 1585 0x100021bb537f25000d52a)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 1586 (packHex 0 [
                0x400000,
                0x1f7ec94cd79da4659e83b8b0c40cac06d7d48040,
                0x11e5222650801b87a8000100184000d45cbbe09b5d45caa]))
              (.leaf 1587 (packHex 0 [
                0x3000000000000f884c10e830018963faf,
                0xfcab1241640117ae4904015787927c81bc610db401380023,
                0xc4502002623a096a66f4d632c103000487431ae9be18962c])))
            (.node
              (.leaf 1588 0x10002925bff991516ab8e)
              (.leaf 1589 (packHex 0 [
                0x180000000000d0fb7cceb042f,
                0x47188179091a8f216841c4754483008b1b41348d4dbd7632]))))
          (.node
            (.node
              (.leaf 1590 (packHex 0 [
                0x700,
                0x1c8d38ea2b24f470bb3de65d31781f941f4d249,
                0xc00000000000003499074879e1529d40e730a1281158074,
                0x5a10153f851c4ecda0ecb50ce004c000d838c10002420290,
                0x7dba6322c780148001918a10006f1c1a49ed6ff68e500001,
                0x7430800231710ced5091eb8441070002025ec7d40a76ba7e]))
              (.leaf 1591 (packHex 0 [
                0x800000000000002430c2e8d5,
                0x7806fce734db84003800145823810024fe81fe65dccb4662])))
            (.node
              (.leaf 1592 (packHex 0 [
                0x700,
                0xa94fdc9963ccfd233ebd8e8c31d62b3034c0449,
                0xc00000000000007591f2bbf5165c2bdc7153216816b00b5,
                0xfd1017c4f10cb949d809198d7805f00139e8c1002e2ede54,
                0x7b4fa44a03801900021d8a100052a5804b3976d0fa080001,
                0xd0308005398c867047ae3a53c1070002e3f85364dbfba1ae]))
              (.leaf 1593 (packHex 0 [
                0x400000000001872a3c6a3658044b97cca,
                0x748f1e22ca037b864906000000000000000a43f4b2897e8e,
                0x8dd6f63a0b40888023ac8e08000da647613ddcf505d80005,
                0xb4404002005c5ca8ee126e9140840008784a94add5844bb4])))))
        (.node
          (.node
            (.node
              (.leaf 1594 0x100487042caf3bc58a41e)
              (.leaf 1595 (packHex 0 [
                0x600000000000076c15,
                0xb70d791f8ebcb861b0910e13f40e94fc80a0000000000000,
                0x1ac60c0a63ccf80a210b360c0098802aff8e100c671e620,
                0x2c3ed9bbf880248003f60a0c000b27fef00ce2c505e80002,
                0xe8406003430d3b959e02a40241060007cb0b31b8d02c7c8e])))
            (.node
              (.leaf 1596 (packHex 0 [
                0xc0000000000023ea37,
                0x1f3b4a8567facfcae7b1481a1816cbd89140000000000000,
                0xdf33510bbb90b39094a84a0e40bf003e650e20139f6f632,
                0x55cb948186002b8005560a1c00322201170b97ce5e500003,
                0xa440e007231a409469cd845f410d0005d99c6c7ded4610d6]))
              (.leaf 1597 0x2000c332b893b34f924fa)))
          (.node
            (.node
              (.leaf 1598 (packHex 0 [
                0xc0000000002b70b0383f1d68791d21e09176e4a87,
                0x808b68f894140000000000001288e009a5d33a8f6ad5e95c,
                0x2f02fc018c852021e1028dd2b294afb69140098001ae9181,
                0x8000395580ddd5df06700000e9880c0079be7bb52639ffc5,
                0x88206000cee9c75f26737d77c0860009d596e88d3351958e]))
              (.leaf 1599 (packHex 0 [
                0xb00000000014155,
                0x14ac6d254ee326f148e8ab240396854c928a140000000000,
                0x80c6f1df529c57534023a6022682fc8275b29224000000,
                0x11a9fdd504fff9babe1a4abc29027c01244b204000,
                0x3c32a087014fa1482113b82c02120087ac38,
                0x70d6ec2a40da244068efe00dc001f7c3060021ef61873c2c,
                0x70bdda005a00074e286001783361fe2497d7b4a0000d9103,
                0x383d8572089f6950f50000190618002240b1d6c6487ed4,
                0xc820c0023259aff243cd7ac6408b0002702946daf8ed98fe])))
            (.node
              (.leaf 1600 0)
              (.leaf 1601 (packHex 0 [
                0xa000000000000f0873,
                0xf643189948e96de887f13417e813b1c89100000000000000,
                0x2032dd8dca3dba66bff8760b00848021f08e1803b8eff96,
                0xcb6950345b00168001d38a18008eafd37f2ce82de9280000,
                0xc830c0002e49936ae48b7eab408b0002bdc6b84493e10348])))))))

/-- Kernel-checked Algorithm 1 certificate for `1538 ≤ b ≤ 1601`. -/
theorem certChunk_024_ok : ∃ node : CertNode, verifyNode node 1538 1601 = true :=
  ⟨certChunk_024, by decide⟩

private def certChunk_025 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 1602 (packHex 0 [
                0x60000000000498a849,
                0x4b78b6d432ac014071b2543c185b7880a0a0000000000001,
                0x134d5c0dbc5ca24ca8b2a3a17817e80c69710118c110ebaf,
                0x10db7a05d6004c000d790c0c00426b210b30b134eea00007,
                0x5040600584076d4d1c1e0f6d8106000fe181746039335726]))
              (.leaf 1603 (packHex 0 [
                0x20,
                0x712d89ed34dc78f140005fe20100026debeb8a8f51b406])))
            (.node
              (.leaf 1604 (packHex 0 [
                0xc00000000000282d69,
                0x81f30d963d3b792f0dd1481a2c16e4389140000000000000,
                0x48a9ae56d27b2bea2e9b9e0e40bf003e9a8e2008bf78beb,
                0x1435852a58802b8005598a1c112e307ad25c09b792c80003,
                0xa840e005120d5295201837e6c10d000f395f3c78b4e554c2]))
              (.leaf 1605 (packHex 0 [
                0x600000000000049b48,
                0xd8efd902463eb7eee6711014040ea87c80a0000000000000,
                0x176ccc529e0fee0464c03a0c0099002b2d8e100ade77174,
                0x1d819e8a4d80248003f98a0c00ee67b7411db42b1cd00002,
                0xec406002d4fa14ba7d6eccbd41060002aad20ca112754f52]))))
          (.node
            (.node
              (.leaf 1606 (packHex 0 [
                0x112b82,
                0x6e1f56ddaab02fc01040029ca30100344f7c6967f2f1825c]))
              (.leaf 1607 (packHex 0 [
                0x18bc2d,
                0x9047799666a97600170004a243010007d9e1334d8de51456])))
            (.node
              (.leaf 1608 (packHex 0 [
                0x700,
                0xc1199f40460d957068936252f1d82b703547fc9,
                0xc0000000000000661a69b77fc75ca7e7cea4616c16d00b7,
                0x8310147d994e8db1a3cbbbed5805f8013c00c10007154782,
                0x647b68728380190002200a100071926627382b475bb80001,
                0xd43080015a0fd86ad81816c54107000442c77f928f32bb36]))
              (.leaf 1609 0x21ea9b18289e25820))))
        (.node
          (.node
            (.node
              (.leaf 1610 (packHex 0 [
                0x700,
                0x63e5d582a947680fe7897609717a1fd01fb1ec9,
                0xc0000000000000541c6c59f33098883edb3de12c1170075,
                0x918e15fe1cb5c296382ffe624004c800da08c1000f478135,
                0xdfb3565e0e80150001940a1000691c58925bb9c3c9180001,
                0x7430800117f5875c9058dc9701070027a21dcf5f03001e9a]))
              (.leaf 1611 (packHex 0 [
                0x30000000000135dd0c2bd74ed98c9a316,
                0x622722235344ab248a053d560ec832ef5d8546440230005e,
                0x24602001b03ac5372e5fa23fc1030003874871a64d1dd748])))
            (.node
              (.leaf 1612 (packHex 0 [
                0x201071,
                0x4d904dc7d0ecf1e0086000ddc2830002f654b17a99c4fc46]))
              (.leaf 1613 (packHex 0 [
                0x600000000003db1cdc64c600251efbf7f,
                0x179722e36e84eb650a0896e6434f44cb9cc77774023c0061,
                0x786060065dbae0ccac4e24af4106000ba56ab8cdb203fca4]))))
          (.node
            (.node
              (.leaf 1614 (packHex 0 [
                0x1003e4,
                0x56ff9022972c606006a000986281001e721a483870893402]))
              (.leaf 1615 (packHex 0 [
                0x300000000002962ea7cea0226bffe096f,
                0xd031ec2df83a87249048c60973f80f07cb8919801fc0050,
                0x60200148da31ba3d7e2f180103000abc090298101740e0])))
            (.node
              (.leaf 1616 (packHex 0 [
                0x800,
                0x26165de31ba9143d0ec2d61e2322e36c84e6a88a,
                0xe0000000000003b7befb055192fdb0c010bd21d82100154,
                0x101800000000000000253560e8c9292a0c99a5b419013e,
                0x5c231c2838901e362bdcbb09ab90060000c7b142000d4e,
                0x2bb7017335e2cf0000d8881000f4969e11a35cb4fee80000,
                0xe8308001b97fcbdf86a2678240880016a064f8ad6e660802]))
              (.leaf 1617 (packHex 0 [
                0x3000000000001a809150ac28da3811900,
                0xa0111a0247827cef09041e856946ab26973e4a7401b4003d,
                0xdc6020031816e22501c2b778c10300036b9ce41598462ad8]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 1618 (packHex 0 [
                0x204c3b,
                0x3a71b40a9ddd8f400a20012fe2830005278b85f60b82857c]))
              (.leaf 1619 (packHex 0 [
                0x800000000003972d58fd7d44,
                0x2a4149c08e238e2146417f9fc4810002d3d3a35f86c255cc])))
            (.node
              (.leaf 1620 (packHex 0 [
                0x800,
                0x74412ca8368ee10bc1afbf1bf1b026642b5fe49,
                0xe0000000000001026197e367bd061394aef5e17818300ca,
                0x811018000000000000003c513797f8a3a270141c841480f4,
                0x3b171c280ad66d9fb531d2f9c92004c00089f142001399,
                0x2c44ee6bac418d0000a08810001d266d7f46629560400000,
                0xb8308000843f751fe43eb4e38088000d88169142087cd0f4]))
              (.leaf 1621 0x100054969630cbc57643e)))
          (.node
            (.node
              (.leaf 1622 (packHex 0 [
                0x102743,
                0xea5c0d6acc88fc800a800144e2810005346bd8a173cf9c1a]))
              (.leaf 1623 (packHex 0 [
                0x400000000000520a04d6260443ab532b2,
                0x7c6f1b627182cad78906000000000000000866c86b696ed8,
                0x2e943bf60a807b801e348e08001d2db2b93e6a1de5480005,
                0x184040000228e1647c3c0051c0840004d1ad67778d4b81f8])))
            (.node
              (.leaf 1624 (packHex 0 [
                0x200000,
                0xfb7c5783b8f548ec8886707606540227187020,
                0x8f1d688e55948135c00008e1820003f769c214d66b48da]))
              (.leaf 1625 (packHex 0 [
                0x2005e1,
                0x20f5cb8c33af170007a000be82830003ce3f02fbde8b8fe6])))))
        (.node
          (.node
            (.node
              (.leaf 1626 (packHex 0 [
                0x1aafb3,
                0xeb8092d1f46601a01a4005c6030100045dc6f7f29da08302]))
              (.leaf 1627 (packHex 0 [
                0x80000000000000,
                0xf7d4e4f35968833c0a99bca1a41be810106100c251767e4e,
                0xa2d0cc7ad900390008568c080079397fc47521d3c5080002,
                0x28304000b37cf5e094a5a82e808400811e420b779a8206ce])))
            (.node
              (.leaf 1628 (packHex 0 [
                0xa0000000000009b,
                0x51d77f5222aa7aa635174a21c27b81ce7a90100000000000,
                0x1295810a54a05c3cfb3eca4072001a7b8c0c0055df08a,
                0xa059ce9da580148001840a0c0075a61af3f7894e2f080000,
                0xb030600a87ff446773e861f2c08500039e7d211fe5fa7aca]))
              (.leaf 1629 (packHex 0 [
                0x180000000000024e69f8368f7,
                0xa7cf2da06d9d88a0a3607935e40301086fd3425ee35e954e]))))
          (.node
            (.node
              (.leaf 1630 (packHex 0 [
                0x20,
                0x9c0343272a299a2d1400038a201000218f976934e8f0986]))
              (.leaf 1631 (packHex 0 [
                0x80000000000029,
                0x8fbd1f1be98232e47ebae822e43d983c0d0920e34c7bc76c,
                0xf90b8dd561006700166a0c08006d5d7ad8cdfc06d7480004,
                0x2c404002bdcb3213be94ea2d0084005a64150a87f5234e12])))
            (.node
              (.leaf 1632 (packHex 0 [
                0x100000000000005,
                0xf60f90adea6af251485e3f21fc246018fc79018c0a0ed8b9,
                0x6369cf50dc0045800b9c8c14005f62042108371c69b00002,
                0xb030a0041f5c6880c830bf9b80890002cf77a1bf9a53f312]))
              (.leaf 1633 0x685cbab9091e2bca12))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 1634 (packHex 0 [
                0x200000,
                0x515d4434acb646c6da99305c04740132a47020,
                0x1adafd13ae8def342400006a1820005abb42479fa57e8fe]))
              (.leaf 1635 (packHex 0 [
                0x600000000000000243d072d3da1ee,
                0x240b710e0e80c480419f0e0800223c1d3d7f571ad9380008,
                0x8c4040021fa11acad308f19c40830002a7201572e21188ec])))
            (.node
              (.leaf 1636 0x10008232184d4f0a7829c)
              (.leaf 1637 0x50063c874e418b96e2436)))
          (.node
            (.node
              (.leaf 1638 (packHex 0 [
                0x600000000003f888dd,
                0x49b9b699d36fdd30fc5224358c4b79e8a0a0000000000000,
                0x5e43ca095631d27096cc1f215c15b80a91810104d036e4f8,
                0x88bd8e76ac8046000bd68c0c003e9696a29f6322c1100006,
                0xa0406000b8ef5f58633553bc81060003b6a197b1090d3ea2]))
              (.leaf 1639 (packHex 0 [
                0x3000000000000c62619b69188b29028c6,
                0x8b8d1541b8818eb7c90409a62a2a84ab1bbc11780168002d,
                0x3c502001da8daf86a765a14b41030011c41952181b225b94])))
            (.node
              (.leaf 1640 (packHex 0 [
                0x120000000000045c8a622c03aae,
                0x8fc9c59c2e33046b04b8e492200000000000006fc4e6d6f,
                0x622d96a79e938bc31033101bb862038000000000000007ee,
                0xa0da380f12b86b4e082f024e00a2b838610414864d91d87,
                0x90be3e00d4001dd83050048d81a6af9cf1ee20a0002bc102,
                0x800f84e64c4d61396e92000040061400043c1f157505f970,
                0xc820a003a9563d5c3951049fc0890002b7d9601d516fd212]))
              (.leaf 1641 (packHex 0 [
                0x500000000000825b02,
                0xd383a888d892464a39718020982103d89080000000000000,
                0x898ca4099fd1b8788370060d00a98033448e0c0144a1da8,
                0x79fa2a45c801b80027c8a0c009eb3a68069998b8fd00000,
                0xf43040008b0d8b39162d02b3c085000a0145b823984aa2e6])))))
        (.node
          (.node
            (.node
              (.leaf 1642 0x1000216133760201236e2)
              (.leaf 1643 (packHex 0 [
                0x80000000000000,
                0xd3c3ef4350a3d234e0b3b613c12d008546100c071c43cde,
                0xe07c900648802a0005178a08001cd6dc4d9d3fc88df80001,
                0x8c304000471a98b0344340bb00840004fe9c268651a54000])))
            (.node
              (.leaf 1644 (packHex 0 [
                0x400000,
                0x4b4d2f3025793186e88c9e3ef1a6251828ef6c9040,
                0x310a710a5ef20a9edc000270204000f3eedd1666213f86a]))
              (.leaf 1645 (packHex 0 [
                0x30b77a,
                0xa5b7ab794bfc49600d6001e4a3040006f45eb08485cc1192]))))
          (.node
            (.node
              (.leaf 1646 (packHex 0 [
                0x4000000000038c80448546f76b6f6a3e4,
                0xf80f22c369c4dfce0a060000000000000021196113f97c5f,
                0x599435420c809e802dd80e08000039694864aadf35000006,
                0xbc40400506a1effef113ae0d00840007f4dc0a45e4640cbc]))
              (.leaf 1647 (packHex 0 [
                0x700,
                0x2befced0bb7381878e4d76bb2723c38e4538284a,
                0xc00000000000023b02003390ee183f699f4fa1ac1cb810d,
                0x969017b35e2425b08910610638074001b320c10474c3172c,
                0x32a6a48ca8801d0002be0a100245d3116de31271c6780002,
                0x3430600211c48214b2e1a6694107000601df354cf33f5cd0])))
            (.node
              (.leaf 1648 (packHex 0 [
                0x1008b4,
                0x980b8e0f04ecc0000560006b82810005ff04bbff55866a9e]))
              (.leaf 1649 (packHex 0 [
                0x10000000000000015b2785b8c,
                0xe19d144368e58470406019b4238200140b687e8a707bfd16]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 1650 (packHex 0 [
                0x80000000000000,
                0x1c754f7935bab157588ac0a13011f007b2f8e0c08a900549,
                0x3658f3ca2b00290004cc8a0800288d6edcf8173417780001,
                0x7c3040048b74c7164645e4d3408400020c4c031ca615867a]))
              (.leaf 1651 (packHex 0 [
                0x800000000000003d6bc0a268,
                0x47764f7ea90985004c8022438401000383caf89ba9ec33bc])))
            (.node
              (.leaf 1652 (packHex 0 [
                0x600000000000000ae0502caa714a1,
                0x569dbf3a0e80c280406a8e080041a57e04797b3e51280008,
                0x7040400164c5309af60c0433c0830004a6e8e1ee52ad3f86]))
              (.leaf 1653 (packHex 0 [
                0x600000,
                0xb6920f78e2f8e9d5bb415cf112816a011f8a89060,
                0x1bb77928ba60932c0c00019c206000a074925326e75dce6]))))
          (.node
            (.node
              (.leaf 1654 (packHex 0 [
                0x80000000000003,
                0x898b5bdced8938720eca9021a81c3810602100c100508647,
                0x8c4d936fa480398008740c0800337c5472098b1b67380002,
                0x2c30400199f394e2c0f6afcf808400042f648628a03d0dea]))
              (.leaf 1655 (packHex 0 [
                0x30000000000000262e9f8df6e03fb6f47,
                0xd7bd0b40b5805afa480400092c95bf8af3f629cc00c80010,
                0xe05040007e3cb1fc6b88074a810300049bd35471646c1802])))
            (.node
              (.leaf 1656 (packHex 0 [
                0x80000000000003,
                0xaf474c65c8356c85f8aa5aa23029d81f883100f59c07294e,
                0x4d8954ca44004d000dd10c08001d57b91da3b1fc38d80003,
                0x440400041d328641caa53d5c08400077ea04c4ab276685c]))
              (.leaf 1657 0x100038dcd5391910cc186))))
        (.node
          (.node
            (.node
              (.leaf 1658 (packHex 0 [
                0x400000,
                0x11bbf0ff27ea8d75bf7f849e0318821682265849040,
                0x2a09c3e55a0d57170000023c2040005203f325a8b25df32]))
              (.leaf 1659 (packHex 0 [
                0x30000000000001e7e402a5a4c98f51686,
                0x604510412dc0d435080404a90a0d1876565fdb740118001d,
                0xb050200003a80d59fd8d75f201030004400f3d11a526b652])))
            (.node
              (.leaf 1660 (packHex 0 [
                0x1000000000000000334e41f39,
                0x728a3ebe9f0782a01fa007da638200383d0901d10b9c28f2]))
              (.leaf 1661 (packHex 0 [
                0x1800000000000b66e3b8bc6db,
                0xc8b2f38298a48ad0e140cef9a4830005f447b9cc7e652932]))))
          (.node
            (.node
              (.leaf 1662 (packHex 0 [
                0x200000,
                0x29a393b4a5aef1cc77800f07a06840242a87020,
                0x5459bc4653607ee6d400000921820021bffb08808b075d6a]))
              (.leaf 1663 0x391a8d456554532b4))
            (.node
              (.leaf 1664 (packHex 0 [
                0x400000,
                0x9359719621d289b8d277b07406140203547060,
                0x3f6c265d90e75dd41a800008a185000396169a431938aa18]))
              (.leaf 1665 (packHex 0 [
                0x200000,
                0xfbad36ebf5ceea54df784f0a009a40456288020,
                0x6c311e1d464a7c76c0000ca18200068be66a40998dd4b2])))))))

/-- Kernel-checked Algorithm 1 certificate for `1602 ≤ b ≤ 1665`. -/
theorem certChunk_025_ok : ∃ node : CertNode, verifyNode node 1602 1665 = true :=
  ⟨certChunk_025, by decide⟩

end Papers.arxiv_2406_06191
