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
# Algorithm 1 Kernel-Checked Certificate Part 21 (`4482 ≤ b ≤ 4737`)

Kernel-verified (`by decide`, zero `native_decide`) Algorithm 1 range-search certificates for
`4482 ≤ b ≤ 4737`.
-/

@[expose] public section

namespace Papers.arxiv_2406_06191

private def certChunk_070 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 4482 (packHex 0 [
                0x10000000000000035cc44c,
                0xcdc2476bbea35c303a00159e43010003224e718b09627ce0]))
              (.leaf 4483 (packHex 0 [
                0x800000000000472a74edbd31,
                0xa128792f12b18bb0fb20f7f384010002b266166e84a6aafa])))
            (.node
              (.leaf 4484 (packHex 0 [
                0x11db6a,
                0x5e3385469baa6fe01520040ac28100360f0faea0b249dc72]))
              (.leaf 4485 (packHex 0 [
                0x2400000000000000f497debecac,
                0x3dce07c61ac0d08048470c1c01aebbd1e2719d54a0080008,
                0xa040c005ab939b04bdcfdde2c08b000403cf3cf03a789a96]))))
          (.node
            (.node
              (.leaf 4486 0x15ea509214fe212712)
              (.leaf 4487 (packHex 0 [
                0x140000,
                0x99d185252f5f0b3f45143e5d45b078f0748692020,
                0x4bc041bfb576cfe5bb79c81390059b6181,
                0x8019160827ec144cf59800022888080009455797dc4c93a9,
                0x2060007a8e40ed82556df180850010a323d29ab2b0e1b2])))
            (.node
              (.leaf 4488 (packHex 0 [
                0x14000000000097b48b89a815f3e0,
                0xb68e78e2b64ac78f8b90029224000000000003536f4aff94,
                0x1cdc574d90a2d44a05ad0484e6204000000000000001bc2a,
                0x1770b74e764c15222849044201c42a387000000000000000,
                0x21b8758e982b0eb923fc9019800585c30604dae060ca5c71,
                0x175a020098001144285000fb53ef39c4e2fa31a0001af103,
                0x8ca5714cefbd3eacc600002a06140011ed4f5925ba9a23,
                0x7020a0007865157ab6a21168808a0003d8bffe41d3daaa68]))
              (.leaf 4489 0))))
        (.node
          (.node
            (.node
              (.leaf 4490 (packHex 0 [
                0xa000000000065f5fbf,
                0x45d095c20e25caec6ed2563c805c871c9100000000000000,
                0x6e46f47c4ed6f6624bbb4ce1241108071110e18092faa28d,
                0x5f973c6c8200260004510a140045168d4eceb9f363780001,
                0x5030a00243d458fb2f9347e3c08a0005a896d8f4aaa49ce8]))
              (.leaf 4491 (packHex 0 [
                0xa000000000003f4ed58e4fe0a4c176,
                0xd85786a2d83c803a4c29010000000000000001eed3c5f118,
                0xec37d294e409c802ce00c0c00e4f880fe71410c7fc00011,
                0x44406002525a6c1dbaa6e78ec10500029a8c6383fb4a8ee2])))
            (.node
              (.leaf 4492 0x100048eb93618299cddd2)
              (.leaf 4493 (packHex 0 [
                0xc0,
                0xf5a3c159e3ef23dc00045020b00036a5df507aee78a4c]))))
          (.node
            (.node
              (.leaf 4494 (packHex 0 [
                0x200000,
                0x122b00d726d9a20df9de24b09e0970042f747020,
                0x16b776aa63c18a29e40000b6182000350d5bde263f65cdc]))
              (.leaf 4495 (packHex 0 [
                0x20,
                0x190ae2453ffb199d858000b8c20100029a373a4ca640224a])))
            (.node
              (.leaf 4496 (packHex 0 [
                0x1008bb,
                0x6b42804290b73aa0092000fe628100049b7869827c5836b8]))
              (.leaf 4497 0x345ae644083e3d468)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 4498 (packHex 0 [
                0x100000000000003db27e70458,
                0xe89d89653e758600636034e1c382000ab91482f3732b917c]))
              (.leaf 4499 (packHex 0 [
                0x20,
                0x3435e36186634f927a8000918201000d44997365892c1ea6])))
            (.node
              (.leaf 4500 (packHex 0 [
                0x100988,
                0x546c7f8f191b15c008a000e8a2810002d7e6deaac691fbb2]))
              (.leaf 4501 (packHex 0 [
                0x80000000000080cdc4d680c0,
                0x60ea7ca293208b70f3a0ebc80401000260780e94ceeaefc6]))))
          (.node
            (.node
              (.leaf 4502 0x59a6d7db1655b5d3a)
              (.leaf 4503 (packHex 0 [
                0x400,
                0x3ae3abc3e4dbb392fe303e0704028f046020,
                0x77100f337e3ffdd00400008e1820002ff63b3f3ae001d96])))
            (.node
              (.leaf 4504 (packHex 0 [
                0x800000000004d701cefe21f282c292,
                0xaf95dce4586cf09b5fc120c0000000000000020fb7f5afdb,
                0x3b477c097ac09a802bd58c08000c221d9e867cbadca80006,
                0x2c4040004b474240bd200bab8084000caa67af3b716ff032]))
              (.leaf 4505 (packHex 0 [
                0x40,
                0x26dad57df25b92df5c000480203000571da98f19dd36a14])))))
        (.node
          (.node
            (.node
              (.leaf 4506 (packHex 0 [
                0x20,
                0x58dec9aeba11bad89800088620100026b436b96a1327c06]))
              (.leaf 4507 0x82acf381b82369d70))
            (.node
              (.leaf 4508 (packHex 0 [
                0x400000,
                0x6a96953fda6924b4819f246b31a0247427c9fc8040,
                0x26415b5f9fc628fa7400023618400033c128e55efeed724]))
              (.leaf 4509 (packHex 0 [
                0x102216,
                0x8aaccb19daa4b7e00c8001b20281000bd84fc1e9249f343a]))))
          (.node
            (.node
              (.leaf 4510 (packHex 0 [
                0x10e934,
                0x99880add2c73190010c002bf0281001cbf1f9a044352a06a]))
              (.leaf 4511 (packHex 0 [
                0x8000000000000c,
                0x5baec87be2865538295fa3a21026a81ba2e0e0f04b3c3267,
                0xee46d5bb4b8047000c010a08003bc275082fb9a280500002,
                0x98304000be1d420dc79f4e8cc08400022705f4703565fb42])))
            (.node
              (.leaf 4512 (packHex 0 [
                0xa0000000000003,
                0x1f8196248bba05b3dcbde2e1cc1fa813d090e1268dd3c07e,
                0xa4d94cb82c005d0012ec8c0c00321a38737bcf9bad680009,
                0x840600235da82f957d96528c105000425236b0253e7fc6a]))
              (.leaf 4513 0xeb27d9055136f1a34))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 4514 (packHex 0 [
                0x100000000000000699ce7633e,
                0xe276882b86a1847040e01a0bc38200063058f06553927b3a]))
              (.leaf 4515 (packHex 0 [
                0x500000000000c47d30,
                0xcf6068bcb1fe78eef092a848687cce8c9080000000000000,
                0x1e33f99ebad946cf47fa42614413b008f9f8e0c0d8b283a4,
                0x73cea27987802a80052a0a080050ec91942a685660b00001,
                0x7c3040005226de3c8133a54c8085002367dc4cdab148fdea])))
            (.node
              (.leaf 4516 (packHex 0 [
                0x1000000000000d28d57fa01d5cc6161,
                0xd227c7a34c4a3051ea8101800000000000000143217da52d,
                0x4d49722c154073801b1e0c1000a316335c4dd4f6c1000004,
                0x7c308001ace9ad598e40569e008800020481cea4e34e9142]))
              (.leaf 4517 0x400060fac61082c53db8a)))
          (.node
            (.node
              (.leaf 4518 (packHex 0 [
                0x200000,
                0x17066909ad25bdf60bdf80e11f16c1e441d2d908020,
                0x1ae79df20c4cfb212c0001e418200074e8764c26e3d30c6]))
              (.leaf 4519 0xcaa2038d119db4f2e))
            (.node
              (.leaf 4520 (packHex 0 [
                0xc00000000000007bb919f195e752c,
                0xb87c82e16c16c80b7748e10011c53ccde050f611bc80010,
                0xc4060000003389d5d0e87f340870002b22c4413123d741e]))
              (.leaf 4521 (packHex 0 [
                0x800000000000010af9abc6e0,
                0x4023712a7f4785004c4022110381004363dbddc3f7a9e01a])))))
        (.node
          (.node
            (.node
              (.leaf 4522 (packHex 0 [
                0x200000,
                0x4d51c36abe99d32941461308e08200344a07020,
                0x90692c625904967bc0000a21820004ab1b8413e3ddb7d6]))
              (.leaf 4523 0x132ad1818c9bba4910))
            (.node
              (.leaf 4524 (packHex 0 [
                0x60000000000000399595768ac46c5,
                0xbb2c55da16416480b0d30e0800162584dcdf1fa84b90000f,
                0xa8404000dcd93068003b7ccbc0830009a791758e506ac90e]))
              (.leaf 4525 (packHex 0 [
                0x18000000000000c827e5836b6,
                0x6618641965e588009380663ba3830007a241fcdaa87b4b2a]))))
          (.node
            (.node
              (.leaf 4526 (packHex 0 [
                0x800000000000194f0e8b09b4,
                0x4d5a2986e4508980bca099f1a401000221d6c7ac53224fee]))
              (.leaf 4527 (packHex 0 [
                0x200000,
                0x1eaf969efd7ac5ef01c47237106131c0d8fec7020,
                0x118592d65ecf4e78d000014a182000647af5959a81903f2])))
            (.node
              (.leaf 4528 (packHex 0 [
                0x800000000000001efca67305,
                0x97c924dfb06784604000197a63810004bbb2b6cb842d61fa]))
              (.leaf 4529 0xec1db4c635644ceee)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 4530 (packHex 0 [
                0x200000,
                0xcb406e8d79d0f7355beaede3b1721eec1e39c08020,
                0xec741c8314cd974d00001ec182000295d1f374773068b2]))
              (.leaf 4531 0x209a9bf8dc241d584))
            (.node
              (.leaf 4532 (packHex 0 [
                0x6000000000000042e2326bd93e7d6,
                0x4b11c46619c1b480f7428e0800f16eba1dea4a0c55080013,
                0x9440400a553d052ea8563c7ac08300027acabfd6003b2156]))
              (.leaf 4533 0x100029e2d2f916c8a812e)))
          (.node
            (.node
              (.leaf 4534 (packHex 0 [
                0x8000000000003d,
                0x181034787ea6551474ead4e2bc3938351b9100f9cc30a0d5,
                0x78033cd3b9005f0013968c080035c4caeedb354966a00003,
                0x9c30400194ff38dcf502f122c08400042b5e5d91b8c59b52]))
              (.leaf 4535 (packHex 0 [
                0x20,
                0x1a34a9506d38a3d1580002fc201000288d053d955e161d6])))
            (.node
              (.leaf 4536 (packHex 0 [
                0x200000,
                0xba4f13517e9690d0adddd9b0ba0bc4060c707020,
                0xb08305b2a2ee03fe00000dc182000717812a85a83a8750]))
              (.leaf 4537 0x2d67b6adda8178978))))
        (.node
          (.node
            (.node
              (.leaf 4538 (packHex 0 [
                0x1000000000001189661c14627,
                0x59fdde1bee538c2107610c6c6402000bf1ca217ac74fa7e6]))
              (.leaf 4539 (packHex 0 [
                0x459628dac0eab551c4f7c029c007d,
                0xdc502000ad3e13441db7b1b801020003f3d6755dd958deba])))
            (.node
              (.leaf 4540 0x1000316434619c4043ef6)
              (.leaf 4541 0x2000556e9023c7579407a)))
          (.node
            (.node
              (.leaf 4542 (packHex 0 [
                0x54b903e705b6539f3f144035000bb,
                0x846020035257fdaee92c2ce741020002f3ae1b1db9f2259e]))
              (.leaf 4543 (packHex 0 [
                0x200000,
                0x26b5b6c0f48e7f9c810232b09a091803f0fc7020,
                0xc70eff077b24cb2fc0000b21820076ce83e42e949f3efa])))
            (.node
              (.leaf 4544 (packHex 0 [
                0x400000000000000177cb62f7e4bab838c127a03fc00ff,
                0x14602001ca2c91d9130eba8bc102000418b27b4f94fc0bd6]))
              (.leaf 4545 (packHex 0 [
                0xc00000000000261,
                0x662e8805da9bceeecfeb5a2682fb82742810140000000000,
                0x76b13f646544dcf0ae32ec0ae0035818c10071c40b9e,
                0xe652aaea74802780048e8a0c0015964dba48f0e903d80003,
                0x183060034b55981d23a0738b0106006fa97301f734c2d45c])))))))

/-- Kernel-checked Algorithm 1 certificate for `4482 ≤ b ≤ 4545`. -/
theorem certChunk_070_ok : ∃ node : CertNode, verifyNode node 4482 4545 = true :=
  ⟨certChunk_070, by decide⟩

private def certChunk_071 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 4546 (packHex 0 [
                0x10b815,
                0x8bb43a2d45aecda013400372c281000276ce713dc77f60fc]))
              (.leaf 4547 0xef8a46714000d278a))
            (.node
              (.leaf 4548 (packHex 0 [
                0x20,
                0x881f0d3eeb14d8956c000a782010005405f5b88d1b97cae]))
              (.leaf 4549 0x1000f313583214e5a91ba)))
          (.node
            (.node
              (.leaf 4550 (packHex 0 [
                0x8000000000046d848c340f70b389f6,
                0x2d4d5623fc60b07f517100c0000000000000017a181b6eea,
                0xcecf4a229cc08d0025bc8c080089c88f2715ce8461f80005,
                0x94404000884bd42a1054bd97c08400021b8d9218bf373dcc]))
              (.leaf 4551 (packHex 0 [
                0x200000,
                0x63648eb05abc112e5d77cf69136182c140da48020,
                0x278b26b99a43815800001901820002ec7caedf82202bca])))
            (.node
              (.leaf 4552 (packHex 0 [
                0x40,
                0x2ecd2eda953851f03000078a20300449e80d43e6ba89a7c]))
              (.leaf 4553 (packHex 0 [
                0x225625,
                0x2e3d7159ee8c95a00fc0027c42830006992e72c5cd54a140])))))
        (.node
          (.node
            (.node
              (.leaf 4554 (packHex 0 [
                0xa000000000000d2e52be41df4db2a4,
                0xe28ef5e2a4367830f4e10100000000000000082cb512e16f,
                0x3b112581cc0900027018c0c00fff88f766211975ab8000f,
                0x884060020c4c4777a8b64f2701050002a29ac83f34d4e784]))
              (.leaf 4555 (packHex 0 [
                0x140000000000,
                0x6305c9ae5d52dd501250f7ff44810c43104d4a2020000000,
                0x4bb1d127bf55c57f28643481cd00aad5181800e43,
                0x8e0728d2e6fab600037f0808006ad55e432beceb92680001,
                0x243040002bc1a2e7d8b42206c0850004f5a6db8c1caeace2])))
            (.node
              (.leaf 4556 (packHex 0 [
                0x1200000000049ae6d5d4c0c0798cfeb0ed058a5b8a0,
                0x19270bb9220000000000009650904973ea5106920ae0bac5,
                0x2068805b4c920380000000000000a105992e50c263a99b34,
                0x8b849044201c4063860000000000000001741a6fb9a7fec8,
                0x3ad31f01640045f02850096eb5e5f359a4b58ca000569102,
                0x4b9b766b822d02a6b00006b0614011971d7ce34aea4f8,
                0x7020a003212ad700bcdb6aec008901df9afb49cf4b1e25be]))
              (.leaf 4557 (packHex 0 [
                0x80000000000000,
                0x9d7eb470284c2da090e7c6e15c15b00a8d38e0c04cc969eb,
                0x89ed3ff677802e0005d40a08007cf4f17f1bdbcbc1d00001,
                0x9c3040011efd54fe1172216b80840004a9616e7c9ea20428]))))
          (.node
            (.node
              (.leaf 4558 0x5ac54c60ed596fa86)
              (.leaf 4559 (packHex 0 [
                0x200000,
                0x9fa8d5fb8c7a44eea78ecc70d60e4c085ce47020,
                0xd90d01ccd53026104000102182000232b22ca40d57b4fa])))
            (.node
              (.leaf 4560 (packHex 0 [
                0xa0000000000001,
                0xdb74184059b8dfcdd50aabe1d420b014ea10e13306d03205,
                0x3f7e0b1408005f8013c08c0c001e597fb68cb721ca280009,
                0x50406005998214adaa3fe7f9010500032d72f157da9d5266]))
              (.leaf 4561 0x435e76894909036ca)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 4562 (packHex 0 [
                0x200000,
                0xfc09656a61d5d61a03391530e60fec09ffa07020,
                0x1e4a38c34de063d3c400011a1820002f12dad277104d40e]))
              (.leaf 4563 (packHex 0 [
                0x600000000000da8d9d,
                0x3cd01f4d5a4efd950251de2c2436b51080a0000000000000,
                0x476632cc33a63511469d48e134122807db08e1032fb64ba4,
                0x7e0fc96a25003b8009060a0c007a9e613ad96b7830180005,
                0x2c3060033edeaddf1de90b34c10600041d81b8f0a1e74896])))
            (.node
              (.leaf 4564 0x975af9d645c895a6c)
              (.leaf 4565 (packHex 0 [
                0x301698,
                0xcb3533cca0eb4a00a400138028400033ddd1cb8493e0286]))))
          (.node
            (.node
              (.leaf 4566 0x236c4661e02a5b004)
              (.leaf 4567 0x67f84013cbc969fb6))
            (.node
              (.leaf 4568 (packHex 0 [
                0x200000,
                0xac0e00e0721cf9bd158226d0f210fc0b23e87020,
                0x1c528578c77648423400012a182000704e4c73d18f60e96]))
              (.leaf 4569 0x3f08018d1d72fdf0a))))
        (.node
          (.node
            (.node
              (.leaf 4570 (packHex 0 [
                0x1000000000000000eab3514e6,
                0xfae007cde44784d049401fe003820008d06dc404006b4246]))
              (.leaf 4571 (packHex 0 [
                0x108061,
                0x3d3f8b472f2005200e80022842810003171b720a4a7d1f32])))
            (.node
              (.leaf 4572 (packHex 0 [
                0x21afcd,
                0x3930bdabde8d8c00108002ae4283000d63211d6cedf8acf2]))
              (.leaf 4573 (packHex 0 [
                0x219c7a,
                0xd3abaedc688a02010c002bd228300e011b6c63c56569dbc]))))
          (.node
            (.node
              (.leaf 4574 0x8909e52e1eaef6b60)
              (.leaf 4575 (packHex 0 [
                0x200000,
                0x67b7e5b82e46b3c11aac53d0c60cf8071b087020,
                0x7082f9b887160afc40000ee18200084a5c736f5550df18])))
            (.node
              (.leaf 4576 (packHex 0 [
                0x40,
                0xdf07d6b85f9c1e9f7c000a5c203000af35d55a9bfad71d4]))
              (.leaf 4577 0x21ab6428d0b07a01dc))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 4578 (packHex 0 [
                0x80000000000000,
                0x3f93f20c77823544819044e15815200a1bc8e0c18924be11,
                0xa112fa929a002d0005a48a08000525140b75861862680001,
                0x90304000a55ba03abd22c45cc0840002fefaac790a893cf6]))
              (.leaf 4579 (packHex 0 [
                0x80000000000012,
                0x77eb6d919da54439c94a2ae2c0399835b92100fa0d15330f,
                0xf8fc42d031805f8013c00c08003b0aa7f263287c9d900003,
                0xa030400007e1fafb1e131c8240840006b4d69745dceea3e2])))
            (.node
              (.leaf 4580 (packHex 0 [
                0x600000000000c0ad49939047ba68f809a,
                0x47631c028442ef4448082e0834249a886e74e9a001c00041,
                0x2c506001a4b51c93e2d6fe9a410600029a57db2dd1e96fda]))
              (.leaf 4581 0x100027cbb9d9eec298948)))
          (.node
            (.node
              (.leaf 4582 (packHex 0 [
                0xa000000000000c229d48bd34e0ebba,
                0x7de268a20c26381b20b8e100000000000000005608487e20,
                0xcbf0c7d60cc06c8018510c0c01004bdd0d3146f8a178000a,
                0xe4406003fc3bf00b52ce1c4c0105000256c11f24be310eba]))
              (.leaf 4583 (packHex 0 [
                0x1000000000000000136339,
                0xed5059ec354806d0170004a1830100063d3107b40f7ec162])))
            (.node
              (.leaf 4584 (packHex 0 [
                0x3000000000005df9730d8320eda71f099,
                0x49b71d22aa033a0b48041ef52cd18b67716451e401d40045,
                0x705020014d5011c244eede40c1030016f6b528f95f5af0ce]))
              (.leaf 4585 0x218a1bfddd550c4da))))
        (.node
          (.node
            (.node
              (.leaf 4586 (packHex 0 [
                0x8480581fab77b35cae320023c0061,
                0x745060047b0d94ef8dab5923810500020d58e214290dd66e]))
              (.leaf 4587 (packHex 0 [
                0x60000000000000ef4e95685153f95,
                0xb35300461a81c80109f10e0802e96c0d52251c0ea6c00014,
                0x8c4040009b48f2d10d0ce5ca4083000b92b9a536946063d2])))
            (.node
              (.leaf 4588 (packHex 0 [
                0x100000000000693615303e7fd,
                0x6f7b359110598ec15ae1a8dee402003b322bd5bbc6d00334]))
              (.leaf 4589 0x30007b7471408bb58c456)))
          (.node
            (.node
              (.leaf 4590 (packHex 0 [
                0x1c0000000000023f40560eb5c77c12803728944,
                0xa05a6047b82203000000000000000ee09de60238d74abca6,
                0xc0819a008cbd18289f06d39d98f982ac5d90074001143142,
                0xdbc4a6aeae41fc36c00010e88100099c91fcb88f98158,
                0x90208007e00270ce804678e4408700024026ead3b286559e]))
              (.leaf 4591 (packHex 0 [
                0x200000,
                0x71e756fc759911fb4766ed4db1c628fc3058b88020,
                0x55b0742147aa89c800026e1820002e3cd7f5339aac65e])))
            (.node
              (.leaf 4592 (packHex 0 [
                0xc000000000000013850ac64a6f,
                0x7623361abec0dc804f788c0800237a919089aaf853a80009,
                0x2c40400019f0551762a185a7808300032dc5a399de4737fa]))
              (.leaf 4593 0x73946330a01dfa616)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 4594 0x10002a184dbb1708469bc)
              (.leaf 4595 (packHex 0 [
                0x200000,
                0x13a5f07242f94128fd57522311614b00f77c88020,
                0x13cd8f6a847e807d9c000160182004ae9e22e8cffad916a])))
            (.node
              (.leaf 4596 (packHex 0 [
                0x4fa9f98eaf15bb92bc07802740071,
                0x7850200086157f221a5025c581020002ef2c8b469be2ca28]))
              (.leaf 4597 (packHex 0 [
                0x600000000000000028d592,
                0x6cbed755bdd6b2301d2006e163080010c82be254abc9b754]))))
          (.node
            (.node
              (.leaf 4598 (packHex 0 [
                0x200000,
                0x3beb8f39197e944eeb42ece510012640cb9607020,
                0x1ca95bbe624225a5c00013e1820005ae1679006563ee9c]))
              (.leaf 4599 (packHex 0 [
                0x200000,
                0x68a642559b22e96fb3dfbfaf1761f501ede148020,
                0x11927d9307a767c49c0001f2182002d35897f9f9a84b352])))
            (.node
              (.leaf 4600 (packHex 0 [
                0x200000,
                0x16d2988bcdc32aeaf2610ebf10412e40d4c2c7020,
                0xea04f357a9f449c30000146182000421e3d2cdc8cca72e]))
              (.leaf 4601 0x778b5c7a5d5803846))))
        (.node
          (.node
            (.node
              (.leaf 4602 (packHex 0 [
                0x3000000000009496c9180b6f1e5089195,
                0x738321633b44737488043fd99b1f3fc53087e10c02140056,
                0x450200362359de828d66fc9c103000320e276cc6934d5b6]))
              (.leaf 4603 0x24caacb2c40793d1e))
            (.node
              (.leaf 4604 0x1000234539aab93fcec42)
              (.leaf 4605 (packHex 0 [
                0x310c8e,
                0x8d987e6cc9cd682010a002b362840003920541aade93ae4a]))))
          (.node
            (.node
              (.leaf 4606 (packHex 0 [
                0x1049cb,
                0x538966dca34613c00c0001944281000475a88564106e480a]))
              (.leaf 4607 (packHex 0 [
                0x180000000000,
                0x8e5f73f731089349324ea4f43683b10234b31c28000000,
                0x2e41581c4b182f066889680e90036f018200048c,
                0x2cadbe8649fed90002ac0810005c56965befbd5e40f00002,
                0x14306000bf1ad31935c5481b00860002521becb53fec0872])))
            (.node
              (.leaf 4608 (packHex 0 [
                0xc0000000000003b71e9ccf613d736,
                0x8393a2b61cc1fc013ece0e10096f3d899899d28e5df80017,
                0x2c4060019c03769a11f117e1410600063d2613d4c78a5bea]))
              (.leaf 4609 0x202982dafa3605752))))))

/-- Kernel-checked Algorithm 1 certificate for `4546 ≤ b ≤ 4609`. -/
theorem certChunk_071_ok : ∃ node : CertNode, verifyNode node 4546 4609 = true :=
  ⟨certChunk_071, by decide⟩

private def certChunk_072 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 4610 (packHex 0 [
                0x40,
                0x2b0835fc6287282c140007d820300155890d8205ef3dac6]))
              (.leaf 4611 (packHex 0 [
                0x40000000000000002c637a1064cb38aa587c603b400e2,
                0x68602000d380dd4a1a82a14501020007b01db5d41c664402])))
            (.node
              (.leaf 4612 0x100023a07c24c2efafd6a)
              (.leaf 4613 (packHex 0 [
                0x180000000000001f20cd9d796,
                0xcbbb23df7bc18610648035fbc383000ce47048fe95c15a4a]))))
          (.node
            (.node
              (.leaf 4614 (packHex 0 [
                0x20,
                0x26274c99fc7fc2fd4c00094e2010009eafb67b08560e262]))
              (.leaf 4615 (packHex 0 [
                0x105d3f,
                0xc65137488f6074800d4001dc02810002fcfdfed0f5b8404c])))
            (.node
              (.leaf 4616 (packHex 0 [
                0x6000000000007e5cc0,
                0x8cfb79eb1fa4e6c54f51a2248827e88480a0000000000000,
                0xa3275834b37a800f2378a61140f800609b0e1007a28489d,
                0xe748e1e849003480074e8a0c00715d51ff73d00060a80004,
                0x6c306000c10f28e7c5bb51e3810600028f3d8c7d0c8c8996]))
              (.leaf 4617 0x24198c4146d8c6512))))
        (.node
          (.node
            (.node
              (.leaf 4618 0x5633846548edfa8ca)
              (.leaf 4619 (packHex 0 [
                0x200000,
                0x684661425e7493c3bccc99090083c0355ec7020,
                0x24e33222403e7960c40000a2182000752bcd2359179a8ca])))
            (.node
              (.leaf 4620 (packHex 0 [
                0x140000000000003,
                0xe227de9160b6cdd2332a4c21c41f08132e28e23a2314ea50,
                0xaad91cc1b6005b80126c0c180042ecf4453bbda866300008,
                0xd840e01304b3656131f0fe69010b0004361f2a907c707366]))
              (.leaf 4621 0x10002707f7b314db90b9e)))
          (.node
            (.node
              (.leaf 4622 (packHex 0 [
                0x140000,
                0xe8c2aecb9beee75d40dad16c45d07c4079d292020,
                0x9651067f9b0d003ded6d08140005cde181,
                0x801f63d1e592fca1da59000236080c0066050c15d23c0de8,
                0x2820400044f02a6c4040705d808500069574239db5377732]))
              (.leaf 4623 (packHex 0 [
                0x14000000000192b3e2a56a241dd0,
                0x95873af8224c47c40c168c92240000000000010f0bad1023,
                0x8f54a80ba54b4c4b85d004b3862040000000000000036a06,
                0x8ed4b7824116f480784b045a01d412387000000000000000,
                0x1fc04ce95828950b6d95301a0005b0430601a6564665f5b0,
                0x886558009c0011b22850021676324e2b9b32bb00001b8102,
                0x8010c2fd587202289d0d00002a861400cb43e3940224b61f,
                0x2820a00489b615c5d4f659ac808a003b8372346139275efc])))
            (.node
              (.leaf 4624 0)
              (.leaf 4625 (packHex 0 [
                0x100000000000000,
                0x2a617a1a093f539f50b3d9e12c11680750b0e180dc617214,
                0xef2d00a7ba802700046c8a140079d052a0973d9604280001,
                0x5430a000ae07b88b55d4966d408900024a66e138eb6bd53e]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 4626 (packHex 0 [
                0xa0000000000171b9ad6c518263960a,
                0x20869b22e83e203cf2490100000000000000049e2dd32be7,
                0x34d6a3557fc0a0002e740c0c0115754b163fa210b7500011,
                0xb4406001c8819488c924e30a81050002764abb6e53b3286a]))
              (.leaf 4627 (packHex 0 [
                0x80000000000002af6f690f75,
                0xc029d961fb318760840054e4c3810008090cc2a3c76900c8])))
            (.node
              (.leaf 4628 (packHex 0 [
                0x14000000000000398f6c92aa09ed540,
                0x327214e1c41f101333d0e20000000000000000606df4087f,
                0xe6eb9c4759405b8012700a18035f4d625fb1fe3d01280008,
                0xd840c00510d3f6024c3b95a5810b000233134e5b1ee41352]))
              (.leaf 4629 (packHex 0 [
                0x100000000000000101856e,
                0x4695e3f433b4c9b027a00b7523010007c1c369c78ffad9ce]))))
          (.node
            (.node
              (.leaf 4630 (packHex 0 [
                0x20,
                0x12838f5d098e1824b5c000c322010003f4ff9b195b7c3b68]))
              (.leaf 4631 (packHex 0 [
                0x8000000000000036fcdbab80,
                0x65ef2786715184503ea01891438100039b6fb11f440b1d8e])))
            (.node
              (.leaf 4632 (packHex 0 [
                0x600000000000b394a6,
                0xc0243b24389c9764f791a2249828060480a0000000000000,
                0x2a0451bc7a4474ea4aaf89e1140f88060d48e10358a89059,
                0x514a235e2b80348007520a0c004548bf76a4b810ded80004,
                0x6c30600ddba03cd1e4ed3fcd4106000a37ad4d71d850583e]))
              (.leaf 4633 (packHex 0 [
                0x10000000000000002ed57d,
                0xa4967b447fd08f3025200a48e30100037b17d1cb1edd91e6])))))
        (.node
          (.node
            (.node
              (.leaf 4634 (packHex 0 [
                0x1269ee,
                0x2dd413071a9a866012e003580281000cd9a661af28e4855a]))
              (.leaf 4635 (packHex 0 [
                0x200000,
                0x3f8cdf3505963d2bc2890cf0d60e70087ecc7020,
                0x3d4bde71761f3b1ee0000104182000aa8401829ce0a99ee])))
            (.node
              (.leaf 4636 (packHex 0 [
                0x1000000000000000568751,
                0xda37a655e94a1750222008ef8301003f893f5eb7d326d3e8]))
              (.leaf 4637 0x300033ea6e136fffc2e3c)))
          (.node
            (.node
              (.leaf 4638 (packHex 0 [
                0x20,
                0x2e59faaaba3120a1b80009b0201000400064aebf5f92bda]))
              (.leaf 4639 0xb3395a41beab20c28))
            (.node
              (.leaf 4640 (packHex 0 [
                0xc000000000000072e550a59a0ffec,
                0x3885eaca1cc1fe0140a60e1005251d115814b0437e200017,
                0x40408005f79cf5854e4a9c70010600047f8cdfb792da95d2]))
              (.leaf 4641 (packHex 0 [
                0xe000000000119cd,
                0xa0cdc2983d224dfb3110824a87818b6ba712180000000000,
                0x228d0d3627cc84d9e1a10fbc3683b402382c1c28000000,
                0x12ebba604e1cb57f6308180ea003735182004a3b,
                0x4310da303183470002ae8810006f38814e171ef917180002,
                0x14306000910e2550ef044839c08700043bdeda1c12043a3a])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 4642 0xfd606436da373191c)
              (.leaf 4643 0x6c1433d459b753cc2))
            (.node
              (.leaf 4644 (packHex 0 [
                0x106a2f,
                0xeb526293892774400de00203c281000306a18b5cd3db666a]))
              (.leaf 4645 0x20002e84b4568184bbeba)))
          (.node
            (.node
              (.leaf 4646 (packHex 0 [
                0x200000,
                0x1892bd11471274893e4ad440ab22435644b1f948020,
                0x2bc9f1cfdfb4834ef0000308202000407b69540ad4c04b2]))
              (.leaf 4647 (packHex 0 [
                0x20,
                0x5fd33249588427dca40008b0201001456838b9fd3f24f34])))
            (.node
              (.leaf 4648 (packHex 0 [
                0x4000000000000000beb004ffa82764019d30e03dc00f2,
                0xc4602000168f5315b1d3ce0b410200045453e74b3594a4b8]))
              (.leaf 4649 (packHex 0 [
                0x10000000000002c7a390ac70f,
                0x78a18a966d9589b0c0609f044402000f0f74176d91ef0f30])))))
        (.node
          (.node
            (.node
              (.leaf 4650 (packHex 0 [
                0x140000000000,
                0x1a3bc54695cd287fa2317fd9b4838c97110a822020000000,
                0x6ee8367c9059955455a89081d700b0e218180a221,
                0x382c9dd91107550003960808003b4b5aebb3999137a00001,
                0x2830400055d2a0a9a05bb9e34085000645e7104f20376a8c]))
              (.leaf 4651 (packHex 0 [
                0x80000000000000554cad07fb,
                0x8ff291dddc2c8560552028dfc3810009fb0085ddd75b617e])))
            (.node
              (.leaf 4652 (packHex 0 [
                0x1000000000000413c010549b0,
                0x46be19691c2188409ac06eac238200022d5d4d24a45e8702]))
              (.leaf 4653 (packHex 0 [
                0x60,
                0x60a361625a861f9560000a1a205000269a291af86646fbe]))))
          (.node
            (.node
              (.leaf 4654 0x256fb4260745813cc)
              (.leaf 4655 (packHex 0 [
                0x600000000000000fb1633a8a02404,
                0x925bdaa612811100715b0e080014b30ab942fff4de50000b,
                0xa0404000ae94d22c4eb1c72ec0830002e07fbc57f3992cda])))
            (.node
              (.leaf 4656 (packHex 0 [
                0xc0000000000000131cc7e14ec6,
                0x6162b37ba140de0050648c08004421f713843b7e11880009,
                0x3c40400255472ca73c79238c00830004f5e0f3e9a61acb76]))
              (.leaf 4657 0xc36fef959b9baebf8)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 4658 (packHex 0 [
                0x1c00000000000b099a0cf155aed32abad0d41c4,
                0xa85b3048c822030000000000000020da4afd225f53c0920f,
                0x1f819d008e7a18288674559b0b359622b8f007500116e142,
                0xb24c34cf3445175f1000110881001ec4c2abfc273dca9,
                0x68208001b1f9d3a635a2f95b408700020c362d452984292a]))
              (.leaf 4659 0x21597f92a5d5443784))
            (.node
              (.leaf 4660 (packHex 0 [
                0x10000000000001be20cc077b9,
                0xf1742102c02e8a90d9c0c37ce402000359d3d6e71fc57c30]))
              (.leaf 4661 (packHex 0 [
                0x60000000000004291f7ccdf2456a3,
                0x88a98a2e1e822b8171f88e080470e8dbaaaf1bcb89400019,
                0x9440200076d6c8a4cd078f17810300025ddf8f7585c13d78]))))
          (.node
            (.node
              (.leaf 4662 (packHex 0 [
                0x56d3d9f8ecc22be60a75c02ec0097,
                0xf060200081af962d8af5219bc1020006c3d926dd4cdeeff2]))
              (.leaf 4663 0x16c8053b72868bcada))
            (.node
              (.leaf 4664 (packHex 0 [
                0x200000,
                0x8f611b66aa6836a4447d5d70dc0eec08fce87020,
                0xe110d50a113aeca5800010c182003478832a9ddb760e92]))
              (.leaf 4665 (packHex 0 [
                0x1029f7,
                0x61ed6196bf849fa00b800175428100147ea9c62d02403c1a])))))
        (.node
          (.node
            (.node
              (.leaf 4666 0x32f8faeb830b7ddb2)
              (.leaf 4667 (packHex 0 [
                0x43f71a12db0993cec82c8028c0079,
                0x8502000c7d2645a3f5c053d410200043f8d97279af3f412])))
            (.node
              (.leaf 4668 (packHex 0 [
                0x40,
                0x70060a8bbc81eaebac0007de203001564d47a0e8e813a52]))
              (.leaf 4669 (packHex 0 [
                0x900000000001520f916f7889058e7a07e,
                0xb86120030a4404e0480c4e518a1a90aba1cdd2a401fc0050,
                0x4c50a0007b35a112bf2b81d24109003066519a055bc35eb4]))))
          (.node
            (.node
              (.leaf 4670 (packHex 0 [
                0x80000000000000,
                0xb5c3fa4f8b1ed524ff0256a1a41c10103348e0c45ddd480d,
                0x4b2942e1cb00378008078a0800c470e1610725f0adf00001,
                0xfc30400017c71ffb42b3eee5808400033107b8f7e6ce5530]))
              (.leaf 4671 0x6459eb90a467acce6))
            (.node
              (.leaf 4672 (packHex 0 [
                0x30000000000010b4e720b26b9de00f268,
                0xe4931862134220dd480404bc62ff99e4d4a1680c018c0034,
                0x8c502001197c0a26ac5fb17f4103000228c4ff797611b124]))
              (.leaf 4673 0x620b33c8b7beef212))))))

/-- Kernel-checked Algorithm 1 certificate for `4610 ≤ b ≤ 4673`. -/
theorem certChunk_072_ok : ∃ node : CertNode, verifyNode node 4610 4673 = true :=
  ⟨certChunk_072, by decide⟩

private def certChunk_073 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 4674 (packHex 0 [
                0xa0000000000000,
                0xeb81667715080929262ca6e1a01b880fb0a0e11ef84a697e,
                0x5a824722f38053000fae8a0c00e4bd8ca1a5781445900007,
                0xd4406003ef153ea4a9b2f395c1050002bdae6d7d98aa024e]))
              (.leaf 4675 (packHex 0 [
                0x200000,
                0x5df108a83a550676bceafa280f24039485474c89020,
                0x1e9ab20ae5a6bd1948000336202000a97d5b475c10a14bc])))
            (.node
              (.leaf 4676 (packHex 0 [
                0x136edd,
                0x87cf4fd8c66715e015e00447a2810003a5b6ebb1826abc76]))
              (.leaf 4677 (packHex 0 [
                0x200000,
                0x3be859bcbd1e7b0c78135f1df14c1a9817831c8020,
                0xe474c4abb5ca102b40001b21820006f202cc71630dce22]))))
          (.node
            (.node
              (.leaf 4678 0x511a3a170aa50b048)
              (.leaf 4679 0x7fab69a22d1e69882))
            (.node
              (.leaf 4680 (packHex 0 [
                0x140000,
                0x35a918d1c05160dc6308da565c768ae70d677e2020,
                0x4d0274e1a15dfea903df781a30091f2181,
                0x80e354dab4163a3a49ea00031a8808000e9df451077da70c,
                0x78204000fe02f80523994c504085000375335428f11adace]))
              (.leaf 4681 0x145b481e58eced98f4))))
        (.node
          (.node
            (.node
              (.leaf 4682 (packHex 0 [
                0x204900,
                0x8f42fb2ab5fde1a00bc0018342830002c6731309536635c4]))
              (.leaf 4683 (packHex 0 [
                0x30000000000ebf72955ff945b0a462427,
                0x74a91fe30643fc6d880419dca4eb3fe492a3178c01fc004f,
                0xd850200075277b3306799465010300bd58fa3f4085734326])))
            (.node
              (.leaf 4684 0x1000435d9f2de3ee65e6a)
              (.leaf 4685 (packHex 0 [
                0x8000000000000003b86717526fe033da861fe060001f7,
                0x946060062e0edf71ad74a240c105000213ff08a5d9cbbb38]))))
          (.node
            (.node
              (.leaf 4686 (packHex 0 [
                0x60000000000000135f36a41a3fab9,
                0xe1a3214a16816900b47a8e0800f1e90c40f078e8f7c8000f,
                0xd84040028713b4e00cc9936980830008c38e6a183b80c680]))
              (.leaf 4687 (packHex 0 [
                0x800000000003822fe85424d6,
                0x9b4ba3f068d18f616ee1d299e401000208d4e026a7e79794])))
            (.node
              (.leaf 4688 (packHex 0 [
                0x504ee7a3e8735e1336aa4030800a1,
                0xb4602001113ac41e560185bc81020049e6025d143d1a9404]))
              (.leaf 4689 0x515c56ed96f8302f28)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 4690 (packHex 0 [
                0x1253ad,
                0x38073b8ab87e5c8013000360a281011063a86fb19550005e]))
              (.leaf 4691 0x2eb754b32845c44d6))
            (.node
              (.leaf 4692 (packHex 0 [
                0x2000000000000d490226eb1fcf786ea98bbc645,
                0x386aa05e7c8203800000000000015b740335c04580a17cf4,
                0xb184a045601d18438600000000000000012d67a90a37e415,
                0x68cabd01680047ac28500cba069fa7e71a22f1e000584102,
                0xb3b3ad57b924a225300006c8614004ebfec45b81bf691,
                0x3820800016c2ee5c47740857408800036e0026d6b67dcaf4]))
              (.leaf 4693 0x200122ecd242f1a814a7e)))
          (.node
            (.node
              (.leaf 4694 0x4d1a32f93e0303c78)
              (.leaf 4695 (packHex 0 [
                0x30000000000004ba5561c43a907e55a89,
                0xbbf310e13f80e96dc7040743287f7452d07d28640118001d,
                0xdc50200014c275c8701b0f5941030004537d7127d0d0584c])))
            (.node
              (.leaf 4696 0x5c79b6c4f5472e10fa)
              (.leaf 4697 (packHex 0 [
                0x200000,
                0x1f3852c8aa3fc62048e430c9791ee2e4c3b3acc8020,
                0x1663dc8913d0696fb80002b0182000b3841a1d166a849de])))))
        (.node
          (.node
            (.node
              (.leaf 4698 (packHex 0 [
                0x80000000000004,
                0x6af41b1d44fbc68db60372a1cc1fb013dd28e0c6fde6b7e1,
                0x840bcd3a99003d00095b0a08001db292677c62fdf4780002,
                0x3430400064798bb8a2bc031480840006a4a23a97fc5a092a]))
              (.leaf 4699 (packHex 0 [
                0x200000,
                0x344f1b270ecc30dfe9a0579310c13a40e32487020,
                0x211771a78b67d24fb000015018200055449dc3261cc6282])))
            (.node
              (.leaf 4700 (packHex 0 [
                0x40,
                0x3c9d8ca3d1c9229adc0008ca20300074c5b13079c2c8fa6]))
              (.leaf 4701 0x100037343e77bcfa8356e)))
          (.node
            (.node
              (.leaf 4702 (packHex 0 [
                0x600000000000001c6b7b0b3f9b2dc,
                0x92cd25ea12410c006df10e080042b0a60bd3d845ab18000b,
                0x604040003c431d128bbcb4f300830016ec9da15b2a80fef6]))
              (.leaf 4703 (packHex 0 [
                0x1009f9,
                0xc82012b5b64f9de008c000f102810002bb61b078b3b9792e])))
            (.node
              (.leaf 4704 (packHex 0 [
                0x140000,
                0x6488efed77cc1b06d083182cc5f880d0815c42020,
                0xf95afcc6ad98528c4a7388149006161181,
                0x800df8b1b9e4b0afbf8200024a080c00514eadae06da6aec,
                0x40206000417dade533757818408500035e4aa0c1140b5e48]))
              (.leaf 4705 (packHex 0 [
                0x20,
                0x10777a6634f6e9af624000a2e2010008b64cece9963f2912])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 4706 (packHex 0 [
                0xc000000000000073315b5b289f74e,
                0x984f890212410f8070438e1000485611f09589a7a408000b,
                0x8840800152124f35caf382a94087000218306921e962d310]))
              (.leaf 4707 (packHex 0 [
                0x20,
                0xbb96bd6da40391f740005382010002e526b758575c97c2])))
            (.node
              (.leaf 4708 (packHex 0 [
                0x8000000000002b159106bb1f,
                0x5638f49035f789b0c0609f07840100087f84a455fee55598]))
              (.leaf 4709 0x40005171969929fc78a3c)))
          (.node
            (.node
              (.leaf 4710 (packHex 0 [
                0x4000000000000000312846a59b6b377eb5d3a04b0014d,
                0xa460200102dc0e5c6242e47ec1020002679ea85077e66b9a]))
              (.leaf 4711 (packHex 0 [
                0x17a266,
                0x53ca2fb5bc41fbc017a004dac3010004f7f38c4cd2ae775e])))
            (.node
              (.leaf 4712 (packHex 0 [
                0x8000000000009fc077b7a7a68a1101,
                0x4a8d46e3644d28576a0900c0000000000000008d5cf0c8d2,
                0xecaa4174cac077001c6b8c0800646fdee67d8fd708500004,
                0x9c3040069a73dc43f97765830084000326432a6d721f75d6]))
              (.leaf 4713 0x4978a7217922d0d22))))
        (.node
          (.node
            (.node
              (.leaf 4714 0x100021be6e862cf31612a)
              (.leaf 4715 (packHex 0 [
                0x100000000000242552f23ba2fa15175c0c340242866,
                0x608c154101c0000000000004edf2b4a881b4bc77288e32c3,
                0x803d6025a6d1c300000000000000053051d307dd59b46c00,
                0xb781260050f518281196565da0f953a2eca0058000ae1142,
                0x5fa575df78587b35a0000bb0810009fbc5b693dd8ba73,
                0x68208000c1b4d6454905241d0088002654d7432c4ca5fcae])))
            (.node
              (.leaf 4716 (packHex 0 [
                0x400000,
                0x1550a8b101d47fb98dd54730a209b00460c87040,
                0x10487e429e555c30f40000ba18400022e97f8439c468c1e]))
              (.leaf 4717 (packHex 0 [
                0x18000000000000ee285bced68,
                0x3bf0cad99b478970bae0978a2403000243cf16dfb1e6b9d4]))))
          (.node
            (.node
              (.leaf 4718 (packHex 0 [
                0x6000000000000074ef6b60d089c58,
                0x5149542a15815580a4930e08006c078e060b396f4720000e,
                0xe440200008f7609caa85c68f4083000746521c70b56192b6]))
              (.leaf 4719 (packHex 0 [
                0x200000,
                0x9010def8008d3e677bede252f1be28082e7f448020,
                0x542458b2c8334bfa40002601820006f4421a74eae4691a])))
            (.node
              (.leaf 4720 (packHex 0 [
                0x3000000000001284d3d6d06cc33249a56,
                0x4e231721ee41e2d648041606d5ed1d8a6ec1a0e801780030,
                0x745020002c5446c84a5fa1b44103000821f0d0a42e2bb9aa]))
              (.leaf 4721 0x2dbaadf566cd086b8)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 4722 (packHex 0 [
                0x800000000000000cfc626318,
                0x78c0adc3b65785204f402454438100054b1519fb783662a8]))
              (.leaf 4723 0x2a694adf1ff3294fa))
            (.node
              (.leaf 4724 0x10005289024975b82cb8a)
              (.leaf 4725 (packHex 0 [
                0x140000,
                0xec72c9c31f7cb3bf48eaabcbc708a230bdfd92020,
                0x10937272cc10a968517e2e818c00846b181,
                0x804533822877afcf808a0002e208080039fe9e1cd9f3ea58,
                0xf820400064feb1c25ddf3e0d008500031b6cd125d166219e]))))
          (.node
            (.node
              (.leaf 4726 0x24caafa6427cca84e)
              (.leaf 4727 (packHex 0 [
                0x200000,
                0x6247f594fca9c08c0a1bc74251c028642f2fac8020,
                0x375537754e84a85680002661820002bd56cd3e94ca1dae])))
            (.node
              (.leaf 4728 (packHex 0 [
                0x4000000000000000d14e30e30b5e437d257b204280112,
                0x2060200030d8d7aff94f291ac10200035988104aef6af13e]))
              (.leaf 4729 0x100044759363111cb1848))))
        (.node
          (.node
            (.node
              (.leaf 4730 (packHex 0 [
                0xa0000000000003722e7fd55b0a1cc0,
                0x464ceb620024e0198b78e1000000000000000064a247b0cb,
                0xb2fa8fe277c0690017268c0c0058bf24587e15db2518000a,
                0x7c406000166e1cf7f0fe740201050068f3cc8265f767ed56]))
              (.leaf 4731 (packHex 0 [
                0x200000,
                0x55d1917a949caecd0dd0186131a0246027a2888020,
                0x7d49484e1cd5891b400023218200cd277d1ea343721bb8])))
            (.node
              (.leaf 4732 (packHex 0 [
                0x1000000000000003d86346427,
                0xc8dd30fb3ad184503e60185803820067a22954aaaa6e05b0]))
              (.leaf 4733 (packHex 0 [
                0x100000000000000a98092741a,
                0xaf2f166b32b584a045001cd1a3820003f1001fae496a948a]))))
          (.node
            (.node
              (.leaf 4734 (packHex 0 [
                0x800000000000e782e0dd5dfd,
                0xa7e4ddb539fc8d31296148d3e401000b3c5543666a3e927a]))
              (.leaf 4735 0x476787fc5c86e9d1e))
            (.node
              (.leaf 4736 (packHex 0 [
                0x2000000000000000490911,
                0xaf89f69f5b23e0f02160089683020007455ef6a544576cee]))
              (.leaf 4737 (packHex 0 [
                0x8000000000000f9731b234fc,
                0x294f3ad5f12388209660698f83810002f465832dbebd8e92])))))))

/-- Kernel-checked Algorithm 1 certificate for `4674 ≤ b ≤ 4737`. -/
theorem certChunk_073_ok : ∃ node : CertNode, verifyNode node 4674 4737 = true :=
  ⟨certChunk_073, by decide⟩

end Papers.arxiv_2406_06191
