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
# Algorithm 1 Kernel-Checked Certificate Part 22 (`4738 ≤ b ≤ 4993`)

Kernel-verified (`by decide`, zero `native_decide`) Algorithm 1 range-search certificates for
`4738 ≤ b ≤ 4993`.
-/

@[expose] public section

namespace Papers.arxiv_2406_06191

private def certChunk_074 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 4738 (packHex 0 [
                0xe0000000000122650c3d1b1dfc1bec76a00ce38451485f5,
                0x68901800000000000011293eb42aa12fc9a6fe34342b02a6,
                0x145271c2d46036a83cc50080f35b00b10022a714200260a,
                0x9ba4aa34afd21f0001d888100038b31d52b4d6d7b1000001,
                0x90308001bc7319e335012f0100870002fce809c298521a3a]))
              (.leaf 4739 (packHex 0 [
                0x19bb2b,
                0xd15bc3c78588020017c004df0301000c1d697cdaf9d6041a])))
            (.node
              (.leaf 4740 (packHex 0 [
                0x4000000000000000a4304c64b8905afe3114604ec016a,
                0x386020005b1a61d49fb2b2e3c10200049af23628c924e9e2]))
              (.leaf 4741 0x7945481da19566d32)))
          (.node
            (.node
              (.leaf 4742 0xfb38deb7925e5c18a)
              (.leaf 4743 (packHex 0 [
                0x60000000000000919c57fa1b79cfa,
                0x3777e2ee1a81c78109ac8e0802114e8d95e565e9a3c80014,
                0x7c4020000d748d070cbc78964083001e922a26d81e2358c6])))
            (.node
              (.leaf 4744 (packHex 0 [
                0x472049e4ab28beeade8d802500067,
                0x6850200137bc34fe522dd5e581020005f3785d2b71fdf55e]))
              (.leaf 4745 (packHex 0 [
                0x40,
                0x174b360c8d7a0bf01c0004b62030004c4bb94905b437e0e])))))
        (.node
          (.node
            (.node
              (.leaf 4746 (packHex 0 [
                0x20,
                0x94224814e9fc844640003ca201002e02b861c350ad753e]))
              (.leaf 4747 0x20b6e7c4f70f235ca))
            (.node
              (.leaf 4748 0x100023bfb48ee9a025c06)
              (.leaf 4749 (packHex 0 [
                0x600000,
                0x11112a54c7d7a80918190712712e172c12b3308060,
                0x1136179022ece7558c0001821860002b25def54e58e6ee2]))))
          (.node
            (.node
              (.leaf 4750 0x39ea8baaf40fe98b6)
              (.leaf 4751 0x26b4d9cf28d023012))
            (.node
              (.leaf 4752 (packHex 0 [
                0x8000000000008847427a2ed4b1b578,
                0x8d4b5de304418042861900c00000000000000051531eebce,
                0x34eae0969940690017260c08006794fc5f1bd6f9fdf80004,
                0x43040009ce1080807a6b5cc808400022e53d87b79c5042e]))
              (.leaf 4753 0x3ab33b60445a8f0ec)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 4754 (packHex 0 [
                0x1000000000000002b2eb608a3,
                0xecd13727d32784603f2018e203820002aec7cd3c484be41a]))
              (.leaf 4755 (packHex 0 [
                0x6000000000080e59a3,
                0x8070fd0c55d897c061922235484ae0ec80a0000000000000,
                0x481abb1a65003ea1633b1be15815400a3140e10a40368786,
                0x7efa80760e8043800b190a0c015354771c121e043b280006,
                0x84060017afc03ec7860bc7ac1060007a00865566c1235c6])))
            (.node
              (.leaf 4756 0x1001b247caeea0a56e396)
              (.leaf 4757 (packHex 0 [
                0x240000000000000087484bf9e8f,
                0x434ed4987a40da804e2d8c18001d0e8f74ee4e347e200009,
                0x1040c00261b8531df6d3c5b1c08b001341be3fe85ecc897e]))))
          (.node
            (.node
              (.leaf 4758 (packHex 0 [
                0xa0000000000018f41e069716ed7705,
                0xd758c122382a80205f59010000000000000000801513e443,
                0xf66a887f91c076001bfa0c0c00d39e5af016ce70ff30000c,
                0x14406002d19daede7ea04d93c10500025084bb3da3c3d85e]))
              (.leaf 4759 (packHex 0 [
                0x140000,
                0x8cd421672f6e6d874278da08c5e87f907f4712020,
                0x107f26db342d79fb75458f8146006016181,
                0x801bd32694ef110380fa000244080c004ef1fbacb690e713,
                0x882060013c5627a0b78cf2a28085001943f921d24b0a87aa])))
            (.node
              (.leaf 4760 (packHex 0 [
                0x140000000000ec4eaedc796b5b94,
                0xb3b84019b64dc7f90ca11a9224000000000005226193680b,
                0x1783c80e4148244d05f304e34e204000000000000016b578,
                0xe315d3ff69aebd47784c047001e44a387000000000000000,
                0x1bb69b60b7e1a0b313d2d01a8005db630606c0ca22994c26,
                0xcdb324009e001222285004340824370303bfed40001c1102,
                0x8006d9fd792331d2fbdb00002b0614005ddd04f7091f3427,
                0xf820a000c40688ae893fbe11408a000d83c378793e2f3d98]))
              (.leaf 4761 0))))
        (.node
          (.node
            (.node
              (.leaf 4762 (packHex 0 [
                0x100000000000001,
                0x75434d27e77e47b73537e13011c0079190e1818fa57022,
                0xf0dfe4c16280278004888a1400ab5f95c8f9f9e349280001,
                0x5830a002f15a4ae522828c5d00890002174fdc832df16d06]))
              (.leaf 4763 (packHex 0 [
                0xa00000000000541c6b38e7843efb7b,
                0x8286ea62f43fc83faca901000000000000000222fe5a60af,
                0x421cacb3ec0a30030100c0c012ce7768ba79f56cec80012,
                0x20406000d9730ce962948a3501050002a65f7858bd574ff4])))
            (.node
              (.leaf 4764 (packHex 0 [
                0xa000000000000a9603076c7bf94f10,
                0x91a40d22382a88206651010000000000000000a740b7ceba,
                0xc7baac5989c076001bfe8c0c019e17deb45073ac6028000c,
                0x1840600339ca1461d51951da410500036d90a4f32e985d02]))
              (.leaf 4765 (packHex 0 [
                0xc0,
                0x12e185bb0c448e8958800048820b0003a1187d60c58746a8]))))
          (.node
            (.node
              (.leaf 4766 0x6b1c8e3c1b08449ca)
              (.leaf 4767 (packHex 0 [
                0x6000000000019ed198,
                0xdbc0038f492ec973f83224355c4b093c80a0000000000000,
                0x43e7712f7e21da35ea4cd6215815400a35a0e10455d3cc52,
                0xbf45f7a78a8043800b1c8a0c01a3f0ea078efaf24a480006,
                0xc4060044a0e5d8e7f6c9af5c1060002c54c8cce4b1f4696])))
            (.node
              (.leaf 4768 0x100023b7ec7f2b4fa468a)
              (.leaf 4769 0x15ee44947ed9d86a4c))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 4770 (packHex 0 [
                0x3000000000000cd73dafbdba1bf7386f4,
                0x14e918220d0215de88040fc080d356ce3ef307fc01880033,
                0xc8502000a2244eb7410b6d76410300024a3c1b057ab51676]))
              (.leaf 4771 (packHex 0 [
                0x200000,
                0x157096c7bf9d7c03406534f50f411540b85847020,
                0x1d26e30a3c050949c00012e182000a99a2e247eb5c40fa])))
            (.node
              (.leaf 4772 (packHex 0 [
                0x100000000000008c19e4c7927,
                0x1cb56fd939d8876084205515a3820004fd6da9a57b31895e]))
              (.leaf 4773 (packHex 0 [
                0x600000,
                0xd19a5e86727388e96d4bbb1112e173c12c7588060,
                0x6e3beb4505d9f7a740001821860003cf028da0f975b6f2]))))
          (.node
            (.node
              (.leaf 4774 (packHex 0 [
                0x1000000000000000b7da8d,
                0x57830ac07dbf5ff027000b2d03010002bc1a027cbce4ef9c]))
              (.leaf 4775 (packHex 0 [
                0x14cca6,
                0x1aee827e4ea7eae015600415828100041395b9c208435dbe])))
            (.node
              (.leaf 4776 (packHex 0 [
                0x20,
                0x12dfb82f6fe94fe8c0003562010009fec0e911883981de]))
              (.leaf 4777 (packHex 0 [
                0x10000000000000016f387cd43,
                0x4138ce72c061849044001c2563820002d4b7d3f9805bb83a])))))
        (.node
          (.node
            (.node
              (.leaf 4778 (packHex 0 [
                0x8000000000000000e18e99eebac5df4e9c52604dc0163,
                0xa0606001f4b176c5d53e6a6841050009b1dbf7afb9d7077a]))
              (.leaf 4779 (packHex 0 [
                0x200000,
                0x61582a969a6342898ca27750d40e48085ad47020,
                0x7aaf26827c25aa8500001021820003f8a58b94799e3924])))
            (.node
              (.leaf 4780 (packHex 0 [
                0x200000,
                0x40625614b55217ae6ea69ef2d180208420e2088020,
                0xe5b37d536d1af7d8000200182000a94a5b855c83b28da]))
              (.leaf 4781 0x2000359df43b562cef15e)))
          (.node
            (.node
              (.leaf 4782 (packHex 0 [
                0x200000,
                0xdce9ec326a81b777bf9b10ea11da2ba435af588020,
                0x41c8ecebfcce58cdc00028e182000896d1252a3b192866]))
              (.leaf 4783 0x6429b4458491dda36))
            (.node
              (.leaf 4784 (packHex 0 [
                0xe00000000004f05f5308209f01644d6943a3e38851c0604,
                0x37901800000000000007a35731cd2a142405d132bc2b02aa,
                0x147c81c2b2e8a4d3e09539fe6f3600b10022e0142002d6d,
                0x99230e7111550001db081000689daa89477f5ecaa00001,
                0x94308000aadc516b4314fe0440870003657618034fc364ae]))
              (.leaf 4785 (packHex 0 [
                0x200000,
                0x5b9366548c024171abc940d3136182013fe388020,
                0x29541ae934c5a514b400018e18200023da4de84deeba7ae]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 4786 0x105b00c1c43a0363e6)
              (.leaf 4787 (packHex 0 [
                0x104f2d,
                0x295175722ff056e00a0001276281000850f4178dcde7e64c])))
            (.node
              (.leaf 4788 (packHex 0 [
                0x3000000000005250eeae96c2d122f4e99,
                0x5b4b19a23bc267c088040a19385ab580b0261b98019c0038,
                0xf0502000add01b86f052320d01030042d397852205cf7a7a]))
              (.leaf 4789 0x260fc33969d1cbeb6)))
          (.node
            (.node
              (.leaf 4790 (packHex 0 [
                0x1000000000000000311bec,
                0x6d1564b4a515e670146003c94281000ab006a104ee07e12a]))
              (.leaf 4791 (packHex 0 [
                0x200000,
                0x982e53c0d4a7d67dee4d990831e02c703753488020,
                0x25f6b2f043c707a5e40002981820014360ee8fd69147ae6])))
            (.node
              (.leaf 4792 0x2ae0a834dd12dd2fc)
              (.leaf 4793 0x100026f3881baff9fc9ea))))
        (.node
          (.node
            (.node
              (.leaf 4794 (packHex 0 [
                0x20,
                0x510d275c4c3a8ae9400046a201000faeb980dfa9da278a]))
              (.leaf 4795 (packHex 0 [
                0x200000,
                0x27d2abd442f2e51c6fff3d55b91ea2dd43a3a148020,
                0x8cf019f41f79bc4140002a81820036a0bd03ec3d54d58a])))
            (.node
              (.leaf 4796 (packHex 0 [
                0x100000000000000c500a2758d,
                0xff99d323954e86506a603b46438200148e48593f87f07cd2]))
              (.leaf 4797 (packHex 0 [
                0x3000000000000001bf6e36,
                0x88b8620fcc873af031e010c30303000bf67408266a5e6364]))))
          (.node
            (.node
              (.leaf 4798 0x22c057f257b3e1e1aa)
              (.leaf 4799 0x28228f9b11275dc86))
            (.node
              (.leaf 4800 (packHex 0 [
                0x6000000000012e356baaa2b06ea80d800,
                0xed2b1dc2bec363f60808232fd0daf3868b9804fc01dc0047,
                0x945060004edd8720c0971b1e41060004bbb7cc9ff8ccc9a6]))
              (.leaf 4801 0x27168ddcd448a2856))))))

/-- Kernel-checked Algorithm 1 certificate for `4738 ≤ b ≤ 4801`. -/
theorem certChunk_074_ok : ∃ node : CertNode, verifyNode node 4738 4801 = true :=
  ⟨certChunk_074, by decide⟩

private def certChunk_075 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 4802 (packHex 0 [
                0x10000000000000003a8482,
                0x3009a96801f35a902be00d94a3010002941e689b75d37c2e]))
              (.leaf 4803 (packHex 0 [
                0x20,
                0x98bcd690c5239d5400035c20100021f805c5c31dd70fa])))
            (.node
              (.leaf 4804 0x27baf7fb4b52621a2)
              (.leaf 4805 (packHex 0 [
                0x60000000000007896e5df423c10d8,
                0x593ff97e21026a81ba4b8e0803f49dabda232e848ca0001c,
                0xc440200015dd243bb16f687e810300026cee670647ecd61a]))))
          (.node
            (.node
              (.leaf 4806 (packHex 0 [
                0x80000000000418534990a477,
                0x3fda9cae4a6c8ef160e1b541c401000392ce7df06ad12246]))
              (.leaf 4807 (packHex 0 [
                0x1000000000002491b88e2c1eca8cc25c50e0ca43067,
                0xc88f46e901c000000000000436ad57461507f945740b31c3,
                0x883e202662e1c3000000000000000306f0b30325bfa2b434,
                0x798129005246182877a722104813b95bf490059000b05142,
                0xe010bea4be5b2626b0000bc881004694fc43d5163bda6,
                0x9820800056511504460b50f50088000776bf46ed1881877e])))
            (.node
              (.leaf 4808 (packHex 0 [
                0x80000000000000,
                0x419e5c45dd6a77f1809aa3614413a808f4a8e0c02d0e6c28,
                0x87ae17962c802a8005240a0800190997fe07dfea6ca80001,
                0x78304000cacc2ec24ecd3c18808400025bffccf030d1873e]))
              (.leaf 4809 (packHex 0 [
                0x800000000000218cfcd1127c,
                0xb8d8a8c7e4288950b6a091e084010006f3af7b7b1ff986c0])))))
        (.node
          (.node
            (.node
              (.leaf 4810 (packHex 0 [
                0xa0000000000009d0c45e411d0cf443,
                0x1258dde2482c882301410100000000000000023b3870b278,
                0x3fd70727a6407a801dc58c0c008938ce6e10272b0410000c,
                0xa84060040f882f77abc0dd654105000271b603ebe119af36]))
              (.leaf 4811 (packHex 0 [
                0x8000000000048c2abc7ceb4e,
                0xed09781625bc8c3109410fc9a4010004e4c73143f84376a6])))
            (.node
              (.leaf 4812 (packHex 0 [
                0x40,
                0x609b0354160dab47840008a620300caa2452b293f141b7e]))
              (.leaf 4813 0x10014d7cf77eb9a78ef14)))
          (.node
            (.node
              (.leaf 4814 (packHex 0 [
                0x1010d0,
                0xb408af04dd87426009c0011b62810007cd8977c3d110e38e]))
              (.leaf 4815 (packHex 0 [
                0x3000000000000eb1510c2578d4ddc243f,
                0xe4891501af4180b48804034568418e59ff2654f801580029,
                0x9850200078663dcdb5c55aa7c103000592fb179c63a069b6])))
            (.node
              (.leaf 4816 (packHex 0 [
                0x100519,
                0xfbec94e88f77f0e00b000159e281093061fd7ba1088935da]))
              (.leaf 4817 0x1000268a81dd267813c8c)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 4818 (packHex 0 [
                0x3000000000000c28851946dd514032d58,
                0x1d8313a18a014addc80402a6a6b5fb838e24815c01440025,
                0xa0502000fafb91beb1323deb4103000302a68891109f5ae6]))
              (.leaf 4819 0x373518b4660451c0a2))
            (.node
              (.leaf 4820 (packHex 0 [
                0x44cf0bddcd265fbd8358802700070,
                0x3c50200015e41d84ee3383f381020003415361163ed07960]))
              (.leaf 4821 (packHex 0 [
                0x20,
                0x8b783325d8b024717c0003622010006dc66ac4e196ffe5a]))))
          (.node
            (.node
              (.leaf 4822 (packHex 0 [
                0x20,
                0xebfc336a6c8b8daa40007ce20100054e5ad3d2662f56f6]))
              (.leaf 4823 (packHex 0 [
                0xc000000000000008530a3e68f7,
                0xc5e8f3bf9a40d10048ba8c0800087d77ca579c70ac800008,
                0xa04040038e466268210a3036c0830008eefe869efbbbae3a])))
            (.node
              (.leaf 4824 (packHex 0 [
                0xc000000000000001214c65032b,
                0xbcc305f722c0cb8045560c08002ec544317f2090dd100008,
                0x5c4040007bf8e19bf8eda353808300083baf3373ccab5d54]))
              (.leaf 4825 (packHex 0 [
                0x204b88,
                0xf3a1ab3fe340eb200b20016042830005086e88b779990bf2])))))
        (.node
          (.node
            (.node
              (.leaf 4826 (packHex 0 [
                0x20,
                0x3c38b094e71a53185c0009622010002c419b0a4033d64b6]))
              (.leaf 4827 (packHex 0 [
                0x200000,
                0x115961334ce631c5460ce3050f611600b92647020,
                0x6b110496f72dfa879000012e182000c798531653a432cfe])))
            (.node
              (.leaf 4828 (packHex 0 [
                0x201c0c,
                0x102eceaf6554d2a00960010a62830002a599b788e36d95ca]))
              (.leaf 4829 0x200049ce3b7e58da01a52)))
          (.node
            (.node
              (.leaf 4830 (packHex 0 [
                0x20000000000008807e0c96df39ac7da1bc041c5,
                0x486cd061bc82038000000000000086f39766c46286bd1a08,
                0x6f84b046a01df363860000000000000005825e400dd88670,
                0xdabe1016e00496c28500773fc05e77e12069e60005a0102,
                0x801e216fe49c4a39372f00006e06140075af9b66bc06a3af,
                0xc820a0389bc1beba3238f43d00880005cdb3e03589288e48]))
              (.leaf 4831 0x7ee0fd64832cc3004))
            (.node
              (.leaf 4832 (packHex 0 [
                0x30000000000152851868e8fc4866b9aef,
                0x9d2f1fe30443f7bbc804173053cf64f2011e4c8001f8004f,
                0x745020006289fdf5d3428ed4410300060a1b81b6ec9c5706]))
              (.leaf 4833 0x651754013c0b082d4))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 4834 0x4b66096a9dbd84828)
              (.leaf 4835 (packHex 0 [
                0x465f6e96c9e37487410c404040102,
                0x4c6020004a71aa4a9adc74e3c10200042d390b99e81098f4])))
            (.node
              (.leaf 4836 (packHex 0 [
                0x4000000000000002bf5a60e4cf1b563218526059401be,
                0xd0602000b6899c32bc951a7cc102000d9134eb2966d863b2]))
              (.leaf 4837 (packHex 0 [
                0x136dce,
                0x7bd9eea923a4bd60142003b382810003816a8dfd11082498]))))
          (.node
            (.node
              (.leaf 4838 (packHex 0 [
                0x600000000000002e461ec52f3c035,
                0xdabb06a616c17000ba1c0e0800536a8a6a5ad78885400010,
                0x24404000cd73a56df75cf15fc0830002202b488b0abb5c92]))
              (.leaf 4839 0x30eaa67e40a70ec0a))
            (.node
              (.leaf 4840 (packHex 0 [
                0x200000,
                0x378d56e5c4a4c3f8984500ad11614a80f6dd47020,
                0x10b3daeb87de6a02cc00015e1820005055399937f89ee76]))
              (.leaf 4841 (packHex 0 [
                0x20,
                0x8fe331d3860ac4ac0003642010003b8359eb3cec7ca4a])))))
        (.node
          (.node
            (.node
              (.leaf 4842 (packHex 0 [
                0x200000,
                0x18e799fc8242850222dfe505531d82b4834f6bc8020,
                0x4444c6ef8ecadf0f40002881820003b53743b01813d646]))
              (.leaf 4843 (packHex 0 [
                0x500000000003d08f6b,
                0xf6aa172bec2cc3d93f23637d850f7b88080000000000000,
                0xa067e15e827951e89b97121180ff80655c0e0c0e5b1e15b,
                0xa986dae45580248003f70a0801b11a2ce131903dc8b80001,
                0x3c306003b702f3de9666e527c0850034f095383080bd69e0])))
            (.node
              (.leaf 4844 (packHex 0 [
                0x100000000000042f5da1d6ceef0a4e2,
                0x62ea66a3684df058e711018000000000000000b5e51e245c,
                0x3728eaa3a3c078001cc00c100084ae0afaa7d348a5380004,
                0xa43080068609da7fd1796ce3408800130490f23c681acd70]))
              (.leaf 4845 (packHex 0 [
                0x600000,
                0x4dae1159dd482792e11ee3e2119e241c2724a88060,
                0x5f0a909c1a7b4776d400022e186000670b788af886a6228]))))
          (.node
            (.node
              (.leaf 4846 0x64207e29d350408e6)
              (.leaf 4847 (packHex 0 [
                0x503f47e345964956e963402840077,
                0x3450200051168e524d24d423410200051fb333b6bc427630])))
            (.node
              (.leaf 4848 (packHex 0 [
                0x49b56e0e0af47d00857b4031000a4,
                0x70602002043d4defb3332eb1c10200061da852e13b9596e0]))
              (.leaf 4849 0x3b0ccaa636f43d23c)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 4850 (packHex 0 [
                0x8000000000013a7ae8fdcc29e0b69a,
                0xff7e8e63e45d807871d900c0000000000000066387ebd766,
                0x8a1e4a6f2fc08980241a0c080002804ba89ea565f7400005,
                0x6830400374550e4506e51137408400037540282dd9ea539e]))
              (.leaf 4851 (packHex 0 [
                0xa000000000001bfdacdc6d053b2d37,
                0x79365d229835182ee0f1010000000000000001c58d5ad8cc,
                0x521f09b5a5c08c8025988c0c00a56ebff678bc952838000f,
                0x1040600167e0f0130804c7fe41050002a799400dd236fee6])))
            (.node
              (.leaf 4852 (packHex 0 [
                0x2000000000000001bf605e,
                0xf655b61ce65a173030a01016e3020003580b74cf2d2a6342]))
              (.leaf 4853 (packHex 0 [
                0x900000000001ae8445556f60f90dc33d9,
                0x6e5320c322843b49c80c3a828957f54f4be6d3fc02080052,
                0xec50a0036bddd4616c8cf1dd0109000493e004557c9fa8dc]))))
          (.node
            (.node
              (.leaf 4854 (packHex 0 [
                0x80000000000cbb766f9a81b4,
                0x1cd7ad5f45a58d9134e15e22c40100076eb2f4f39475815e]))
              (.leaf 4855 0x6c2abd5cc9de6afd6))
            (.node
              (.leaf 4856 (packHex 0 [
                0x12a9b9,
                0x12173138263160e012200320428100024b15d46fcda7bf9a]))
              (.leaf 4857 (packHex 0 [
                0x60000000000000bae1c524c44e34b,
                0x6f42dd221a41c18103b70e0801baa33114245a38e6f80014,
                0x2840400438243152e320735100830002575fc4a5f306d2f0])))))
        (.node
          (.node
            (.node
              (.leaf 4858 (packHex 0 [
                0x80000000000001439c628470,
                0x1fe4326d894387307f204fc9c381000b12ac6b8608a6942e]))
              (.leaf 4859 (packHex 0 [
                0x800000000000003921581bf2,
                0xd66cfa04f2a484a044401c498381000c70f2ad6ef69fc4e6])))
            (.node
              (.leaf 4860 (packHex 0 [
                0x100000000000e847cbffaa66af23b22,
                0xb18853e50885d8dae7a1218000000000000007f90f223461,
                0x786664992040b40038818c1002590bae686fc8090cc80007,
                0x484080015efa1597ef969ab30088001e2e0fe04db7d2c1e2]))
              (.leaf 4861 0x100039177e5222174f776)))
          (.node
            (.node
              (.leaf 4862 (packHex 0 [
                0x80000000000518a6f3db1d305c7470,
                0x68e6e5244c6b7897d7b900c0000000000000017c9844c2e8,
                0xce8e75bc2dc098802af28c080029211f421659988e580006,
                0x1040400125befe5fe8bc3fd5408400044996598b133027ee]))
              (.leaf 4863 (packHex 0 [
                0x116189,
                0x8c23a5ad3b3e8160112002d4a28100085efc09deee643baa])))
            (.node
              (.leaf 4864 (packHex 0 [
                0x100000000000390fe9f9b0c51,
                0x67d93105ccb98d512c414dff0402001bfda5d2f7d97e6922]))
              (.leaf 4865 (packHex 0 [
                0x1c00000000000241da479ff65ad50ad3e3bd0c4,
                0xc05da04c042203000000000000008ff8806752bb560b7467,
                0x5c81a60093bc1828a4ed6539a11f9a9906500770011f1142,
                0x3f4cd6b05e8e85d900001168810002d4b223101310e98,
                0x382080003d9b05c8ef80c3644087000dd97c956423c36b9e])))))))

/-- Kernel-checked Algorithm 1 certificate for `4802 ≤ b ≤ 4865`. -/
theorem certChunk_075_ok : ∃ node : CertNode, verifyNode node 4802 4865 = true :=
  ⟨certChunk_075, by decide⟩

private def certChunk_076 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 4866 0x33894a1927e37e236)
              (.leaf 4867 (packHex 0 [
                0x140000,
                0x1067d4b2dc8b5a0b6b69007e0462086508ab172020,
                0x1190a0b8f2f689d4776c2f81540066d7181,
                0x8022fbe6ca97dea2868700026208080002e8793f4a3a293f,
                0xc820600114f564a8756aa5f4408500026ecfcb73e5fe352c])))
            (.node
              (.leaf 4868 (packHex 0 [
                0x200000000000000043893d,
                0x10a91cbbc3540db02160089a6302001464b52e4ae30692d4]))
              (.leaf 4869 0x10002b457998870401392)))
          (.node
            (.node
              (.leaf 4870 (packHex 0 [
                0x80000000000000568eec5403,
                0xc0afbe1b6e7485204f40245503810003ab369e508a5a1182]))
              (.leaf 4871 0xa6024fc6f96701686))
            (.node
              (.leaf 4872 (packHex 0 [
                0xe000000000004d7786f4931e7272a4e9fea862f84008401,
                0xb101800000000000001e4ed350408f706071f8fac250229,
                0xe71c1c29bc6d1a9de5f163465c10095001a0d142000321,
                0xeccaf9daf419880001778810009c3b304aac8f24df100001,
                0x50308002e3d66f368874bf2080870003e2a0b870cd61ca36]))
              (.leaf 4873 0x29daab3c5bdbbc92a))))
        (.node
          (.node
            (.node
              (.leaf 4874 0x100082cb8b7ce4a9eb340)
              (.leaf 4875 (packHex 0 [
                0x54d35c58aefc7e8c5fe48029c007d,
                0xec502002432659d3e8a72928c102000256399ee993c4f5b2])))
            (.node
              (.leaf 4876 0x100025edb3f1665851b80)
              (.leaf 4877 0x300029ee9fc4a28298466)))
          (.node
            (.node
              (.leaf 4878 (packHex 0 [
                0x10d3e2,
                0x9f3e2e939a3c32200fc0027c4281000cf53c42fa559b9e80]))
              (.leaf 4879 (packHex 0 [
                0x119484,
                0x2f85d5f6b6de1420108002ad62810002325f852d3f3cc7c6])))
            (.node
              (.leaf 4880 (packHex 0 [
                0xe00000000002570,
                0x5b5c2f21f0a490a0fc573a42866a88cb3a90180000000000,
                0x1e71b223fa595d20891ef82431833c01c5981c28000000,
                0xda912c3e20297ad17e4180d1002db2182001784,
                0xf2cd3c93fa3a9d00024d081001361eda89d9b53489580001,
                0xd8308001ff91c9b5b397941e80870005e03c60437a5fef9a]))
              (.leaf 4881 0x62dac87d139b344a2)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 4882 (packHex 0 [
                0x13a2b3,
                0x6c9a441ead93a5a0142003ba0281000ae3f38b1f37ad838a]))
              (.leaf 4883 (packHex 0 [
                0x20,
                0x24b30c511864c2abe00004fc2010005df3318f56d75bdae])))
            (.node
              (.leaf 4884 (packHex 0 [
                0x80000000000006,
                0xa05526d99d1e6287ae56d161e021d81629d0e0c6a7ef9903,
                0x5b61c74f0a8040000a238a080008231b575d9511d2580002,
                0x503040294a7b4c75ab864aa300840117d1c4433ec4db1498]))
              (.leaf 4885 0x200027b94c60c5efe7112)))
          (.node
            (.node
              (.leaf 4886 (packHex 0 [
                0xc0000000000003f,
                0x6aa2281f1595200d40380221c27c01cf538e140000000000,
                0x18ba3554ca6406ba37febc09500296f8c10071f53f53,
                0x6bccea8b5680230003b48a0c005a831092f70fbf02900002,
                0xa4306001614e7909ffd300b7c106004b020a4a3bea3a562e]))
              (.leaf 4887 (packHex 0 [
                0x80000000000011ea13d3ebb8,
                0xd68de482c3b787307ec04f562381000755402cba95e3caaa])))
            (.node
              (.leaf 4888 (packHex 0 [
                0x10d5e5,
                0x26dd9ef2c823ca800b80017a028100030527a226a4032d0a]))
              (.leaf 4889 (packHex 0 [
                0x40,
                0x51ae93f6e68910f8c00067c2030003e1333a11c1e8fd98])))))
        (.node
          (.node
            (.node
              (.leaf 4890 (packHex 0 [
                0xc00000000000364,
                0xb39d63479531b6b5a945062d03b9038cbd90140000000000,
                0xe3c708cb312686bd1a970c0d10048a38c103975736a5,
                0x5385c7aa3f002d8005ce0a0c0068fbec23b17c0be8800003,
                0xb430600da5ab42b51ccd7e070106000338b5d1800ddc93ce]))
              (.leaf 4891 (packHex 0 [
                0x20,
                0x284839ef6a85794900003ea2010004e8e0bd273061930e])))
            (.node
              (.leaf 4892 (packHex 0 [
                0x6000000000002996d08d8bb7429df115f,
                0x903b1b426f02c63208081e0828affacdb3fa160801b4003e,
                0x8c5060039b629a87b476655ac1060002c7e924244a642d74]))
              (.leaf 4893 (packHex 0 [
                0x60000000000097aae5,
                0x2960c4a17c12dd7c6ff1ea2db439fc2c80a0000000000000,
                0x17d4b4a4cfb85166598f1b213812b0083ad8e10669c9c638,
                0xe64a02eee8003d0009580a0c0060e2f4bbb4966de2080005,
                0x4c30600359795bf1b975b3d8c1060014790a4c155efe8346]))))
          (.node
            (.node
              (.leaf 4894 0x30296c4a7dada3290)
              (.leaf 4895 (packHex 0 [
                0xa0000000000000,
                0x7dc6ccc13a41549021a1afe1901a280e6c50e1246279133f,
                0xfdecac399e0050000ea30a0c0a3dadd2503b26fce0e80007,
                0x6c406001772ac448d83379c381050004dfee8067ce598cc8])))
            (.node
              (.leaf 4896 (packHex 0 [
                0x14000000000000266e6fcde9f999901,
                0xefb43b61d420b814ec70e200000000000000018832837408,
                0xdaef227c2ec05f8013b68c1800f54dea1360a4612df80009,
                0x4840c002beb35231efc1e3d2810b00032e456a870d84d5ce]))
              (.leaf 4897 0xa704a88b82b0b7c52))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 4898 (packHex 0 [
                0x140000,
                0x21390511281868464a29615a2c60882e084e4a2020,
                0x44ba08a807bfa78443d91814d00635e181,
                0x8015b30e08641ffa6faf000252080c0045fc6ba0128db8e9,
                0x68206003af48b962f658002d00850054b31fec2f84442ed4]))
              (.leaf 4899 (packHex 0 [
                0x140000000000bb6ff96069ac8c3b,
                0xbca55faf8e4f482e8d2fbc122400000000000e00a5231371,
                0x9c2538d48295b44e0617051442204000000000000025d1c9,
                0xe836900e229a1fedf84d048801f4d4387000000000000000,
                0xc9013feab82bb6927c5fd01b000607430617108e562faa86,
                0x649b9800a0001292285001374ab8e1870dff8360001c9102,
                0x80028c7ba4f7f0f9d23b00002c06140097797098253d56c1,
                0xa820a000fa449eb783067c9e408a002394efa6e1f20d95e0])))
            (.node
              (.leaf 4900 0)
              (.leaf 4901 (packHex 0 [
                0x100000000000000,
                0x2a8ee5f316d053b220d3e9a134122007d3b8e180d60a6658,
                0x92fdefd58d00280004a50a140057add5d0c21ab711e80001,
                0x6030a00166ad48bde9a480fb008900021fe0f461dcc7c73a]))))
          (.node
            (.node
              (.leaf 4902 (packHex 0 [
                0xa00000000001082717215fc7a9654b,
                0x8af920e3044178427b910100000000000000035207e9e97d,
                0x553aa5e79640a68031b40c0c00d2289c7e302b3208300012,
                0x94406005667f54b1a401c618c10500045bb7774e543bf38e]))
              (.leaf 4903 0x875020bf3c91e622a))
            (.node
              (.leaf 4904 (packHex 0 [
                0x1400000000000058a97621abb8cd876,
                0xb06eb861d420b814f248e200000000000000004a68bb96d7,
                0x2e20fd4307405f8013ba8c1801faaf5a06ca22903a880009,
                0x4840c0029344ec391b03173b010b0002e519a939cb4240c6]))
              (.leaf 4905 (packHex 0 [
                0xa0000000000002,
                0xe71f2d7540b80dace6b13961901a300e7158e12cf6d3640b,
                0xc6ae7d3b1d0050000ea70a0c0046aca3dcfbc69b8fd00007,
                0x6c406001d7b1942048787c98c1050006e7b440ae7ce5603a])))))
        (.node
          (.node
            (.node
              (.leaf 4906 0x36418ed921edd86b6)
              (.leaf 4907 (packHex 0 [
                0x6000000000049818ae,
                0xb1dabd61f4daa330efb1ea2dc43a1f9080a0000000000000,
                0x257d78984ae66ca4cd93d4a13c12b0083ee0e10b005cb4e6,
                0xa7c93b0aa5803d00095b8a0c002ab5e2563a482592080005,
                0x4c306001b2afc37f3603675ec1060002eedfad954c13f586])))
            (.node
              (.leaf 4908 (packHex 0 [
                0x600000000000aafa380902cb54f581028,
                0x5b5f1b627002c82188081698aa08abf294d8fb8801b8003e,
                0xa8506000bb806c306f948e934106000238cd80e740501e6a]))
              (.leaf 4909 0x26d0f117a77adf53a)))
          (.node
            (.node
              (.leaf 4910 (packHex 0 [
                0xc00000000000649,
                0x747db481ea57df666807362d03bb038fd610140000000000,
                0xebddf31facd8376fdb5b440d18048d60c100c0a564b0,
                0xc7d0550e0b002e0005d10a0c0071176cae8975a3c4580003,
                0xb4306000e357d37c4f276a1bc106001d4dffe09e1f7654e4]))
              (.leaf 4911 0x91919cb934ab660a4))
            (.node
              (.leaf 4912 (packHex 0 [
                0x100000000000000246435b,
                0x410411c2929ff030352012abc3010002426b322258f2bfe2]))
              (.leaf 4913 0x10003f4eef5b00c77b842)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 4914 (packHex 0 [
                0x180000000000,
                0x10e0a623bd53987558ba4850c4384fc03a3141c28000000,
                0x1ac38dee7bebdf54b45a3812b005330182000bb8,
                0x4ed30ca555f6560003b7080c00577b3880f89f7c82080002,
                0xa83060005db5def1d2c2676e8106003edbf1e84034f2101a]))
              (.leaf 4915 0x8cee56de97d5d8ea2))
            (.node
              (.leaf 4916 (packHex 0 [
                0x400000,
                0x146807968447cd1c2b2c94070f210fc0b24647040,
                0xe8f9c9883c8f73e8400012818400022987f40357a812da]))
              (.leaf 4917 (packHex 0 [
                0x80000000000008,
                0x94206d99c1d26fbbb26b8e1c41ee0130190e0c35a97298a,
                0x5464c7138d803b8009088a08009693a67f30b7f8c7680002,
                0x2430400139736c3cb97abe7540840016552b8c5495232cea]))))
          (.node
            (.node
              (.leaf 4918 0x5de519c9c4462c18a)
              (.leaf 4919 (packHex 0 [
                0x80000000000009fcc021c5c8,
                0xf3517857d49587a089805ae383810003b929d187365571e2])))
            (.node
              (.leaf 4920 (packHex 0 [
                0xe0000000000ac5e,
                0x6f3a7a15f741da8f3c259e42c67288ddae90180000000000,
                0x3054c8390c9e1e7ec481e1c31834001c8b11c28000000,
                0xd74f85fc9494f3321d0980d1002df21820015e9,
                0xe6bf5c5d69c94b00024f881001ef17b567b340fcddb00001,
                0xdc308001d57bb82163e0374fc0870006fc7a76b2d3bc1c38]))
              (.leaf 4921 0x8cdc3ac0858ca6436))))
        (.node
          (.node
            (.node
              (.leaf 4922 (packHex 0 [
                0x101377,
                0x9136eed7afc4a3800a000128828100028b7969e26d237e8a]))
              (.leaf 4923 (packHex 0 [
                0x12da08,
                0xa94bbb7775b7cba01540040cc281000f1523c34ede6296ce])))
            (.node
              (.leaf 4924 0x841621ccee769a730)
              (.leaf 4925 (packHex 0 [
                0x400000,
                0x6700b1374b2f46aa0037430a409f40492207040,
                0x191c2f88db7d8ebe0c0000be1840009b6134e6f66f9479a]))))
          (.node
            (.node
              (.leaf 4926 0x4b07ef6598bf8c2c8)
              (.leaf 4927 (packHex 0 [
                0x80000000000000,
                0x28cb267237c01fab5a89a9212c11a00779f0e0c089a62c01,
                0x4efd0d548a802700047c8a08003ed33f39d80ce35a180001,
                0x58306010674dcb5220b7c9248084000600b0ceb177ac642c])))
            (.node
              (.leaf 4928 (packHex 0 [
                0xe000000000006d113100f4deb19206f0734462fc407840c,
                0xd390180000000000000448b7db228dcdc8ed62514c25022c,
                0xe9521c2b32770c49dceb1bd1d3d0095001a40142002601,
                0x7426e57f2baeeb00017a0810004c7eec1aab1dbeda880001,
                0x54308000d048381d955bf44980870002331057de51cf856a]))
              (.leaf 4929 0x29e46865af79ad74a))))))

/-- Kernel-checked Algorithm 1 certificate for `4866 ≤ b ≤ 4929`. -/
theorem certChunk_076_ok : ∃ node : CertNode, verifyNode node 4866 4929 = true :=
  ⟨certChunk_076, by decide⟩

private def certChunk_077 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 4930 (packHex 0 [
                0x550b7c59575e354408aac031c00a9,
                0xa06020009b8ddbe15a2c4dc28102000280b29c1a58deea7e]))
              (.leaf 4931 0x4a6cf49362ca050ec))
            (.node
              (.leaf 4932 (packHex 0 [
                0x10c09b,
                0x3f42b91e2041e201220032142810004b4095130504d894e]))
              (.leaf 4933 (packHex 0 [
                0x6000000000004849523701a8253fdafce,
                0x81331ac25c42a2dec8080d5518e53a1191783a0401ac003c,
                0x70506000c46a3a404002bad5c10600161358f018d0cdfd6e]))))
          (.node
            (.node
              (.leaf 4934 (packHex 0 [
                0x3000000000012859386fbac6f29fe37e9,
                0x4831230373c4f7ba0805fc8f11879f35c8cf7b380228005c,
                0x34502004d4b0f03bdf84c01ac103001649e53077574a08a2]))
              (.leaf 4935 (packHex 0 [
                0x1c000000000008802a8d9f920b8cf3ef1485fc4,
                0xc85e704d1c2203000000000000002f18a6771ac80befd451,
                0x1781a90095801828fb7d2bfcb932fad00c0007800121d142,
                0xa799f29dd32d94613000118881000634f12b8df958131,
                0x18208000ecf0bd49129c52edc0870007e0e92ce6c5746096])))
            (.node
              (.leaf 4936 (packHex 0 [
                0x10000000000000001d10d8,
                0x58307959191cc1b01b80063d43010004b5b9914a569422ea]))
              (.leaf 4937 0x314f66f1ed9ef05c2))))
        (.node
          (.node
            (.node
              (.leaf 4938 (packHex 0 [
                0x20,
                0x5c63978bfac25a30ec00096a2010002bc5f4d8d0565d0a0]))
              (.leaf 4939 (packHex 0 [
                0x6000000000000021496f3afecdb63,
                0x8470213a1401330089b38e080044d0abb852cd9a3300000d,
                0x3040400123922d779286940f0083000275a5dc0a03402866])))
            (.node
              (.leaf 4940 (packHex 0 [
                0x18000000000000019ed96dcb3f2,
                0xdd1322f91cc0b58039478c1000c9256a0fe630539b380007,
                0x584080018432526f88d54e68c087000646e4748bb9c7829e]))
              (.leaf 4941 (packHex 0 [
                0x200000,
                0x8c5ca95351c015247acd38f712216001126e48020,
                0xbb7dfb1c133be9d9400017018200033eff85c08973834e]))))
          (.node
            (.node
              (.leaf 4942 (packHex 0 [
                0x80000000000000253ba7b458,
                0xaadd48ccc49384e04a0020644381000337b87e6b27021740]))
              (.leaf 4943 0x2e8b9531cdee74a4a))
            (.node
              (.leaf 4944 (packHex 0 [
                0x20,
                0xc7522f9564a58a8e80004c62010002934a00e2f3fe947a]))
              (.leaf 4945 (packHex 0 [
                0x80000000000060860fe409da,
                0x87b6282df9098a10cc00af7224010002730a4239ab257732]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 4946 (packHex 0 [
                0x80000000000000a2ddc29cd1,
                0xff21b89867e7855053402772c3810002e0b076c8c3450136]))
              (.leaf 4947 (packHex 0 [
                0x80000000000011,
                0x14a5d4acd88cfd22a710b6a2dc3cd03acb2100dccf70b16f,
                0xc9c5c0bd4880638015108c080001aee30ed3859ffdf80003,
                0xc4304000c6e71bae1da892d7408400038cd5cea9e959d694])))
            (.node
              (.leaf 4948 0x100022dec22bbdfb496f2)
              (.leaf 4949 (packHex 0 [
                0x200000,
                0xfcf9c21f424cf71dfd47ddf4d20230fc4112608020,
                0x1764e438b4efefdbc00002ce1820004a15c97e2943fe9d8]))))
          (.node
            (.node
              (.leaf 4950 (packHex 0 [
                0x4000000000000001cad330971c5fa04f7c33e04580125,
                0xc460200190f1a46f7aae1bd04102001b2892d7430bdf38ca]))
              (.leaf 4951 0xbe2a2a6240134ad88))
            (.node
              (.leaf 4952 (packHex 0 [
                0x6000000000000a95521565c2cbe1f,
                0x3c9036a220825d81aaf40e0805a3282df1013b7addf0001c,
                0xc402000d36c15e3941b873b41030004c0223a6a5157b1a6]))
              (.leaf 4953 (packHex 0 [
                0x40000000000000008f032287defa3518c96660468012c,
                0xf0602000b3fe7f15bf18ab320102000210ffe0aabf36fc8e])))))
        (.node
          (.node
            (.node
              (.leaf 4954 (packHex 0 [
                0x6000000000000dc94fee3b9465fd817f3,
                0x84cd1541b6c18c0bc8082773d3fcf974b7ba89640158002a,
                0x5850600189f63546cb46b2c3410600034ab711a84086e4da]))
              (.leaf 4955 (packHex 0 [
                0x200000,
                0xb7ebea9909d4c7a640782eab1521b54189be08020,
                0x25e09a598a3e6ab9cc0001b8182000537e62ace0fc17452])))
            (.node
              (.leaf 4956 (packHex 0 [
                0x100000000000282da37973953b7f8c2,
                0x688e48e3744f305b4e21018000000000000001b6294c32f4,
                0x66e0cc11394079001d4d8c10018406a518ef775240f80004,
                0xb03080009cb21f1045bb299c40880003bf7b32b9591919c2]))
              (.leaf 4957 0x1000555140330fa08ca2e)))
          (.node
            (.node
              (.leaf 4958 (packHex 0 [
                0x400,
                0xc7e951c496e6006af8d78e078402dd686020,
                0x2ca35d37964418a91c00009618200040ae8080bb15acc4e]))
              (.leaf 4959 (packHex 0 [
                0x100000000000,
                0x9d868433ab6f91b0086ccc0ff80656e0c0c0a38aac53,
                0xdd2a4e030b00248003f68a080039fa68ee7c3e06af780001,
                0x3c304000871b9f3fcd03a560008400027230c943a1c9e86e])))
            (.node
              (.leaf 4960 (packHex 0 [
                0x600000000000018c7bb1a1b928844,
                0xd41775561fc2478191670e080283741c095de7179658001a,
                0xe840200102f9f50c4180229b010300030a0b6bb1f5373f4c]))
              (.leaf 4961 0x2551169f981d7e844))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 4962 (packHex 0 [
                0x119424,
                0x2bd336052ca2194011a002fcc2810005175d17666384cd82]))
              (.leaf 4963 0x3c1156bd566ebe03e))
            (.node
              (.leaf 4964 (packHex 0 [
                0x2000000000000000420e75,
                0x7edf372973092870242009d8c30200039fd28c5ba6843722]))
              (.leaf 4965 0x200020294103202c29de2)))
          (.node
            (.node
              (.leaf 4966 (packHex 0 [
                0x200000,
                0xc35d723d59f9b02816f90684b1621cf81b21e88020,
                0x272bf8904774cd0800001ce1820002d216c2441088c4d4]))
              (.leaf 4967 (packHex 0 [
                0x80000000000005dc7597d977,
                0x749bf5ff4dfb87b08b205cae43810006ccf50c14ec8f4bba])))
            (.node
              (.leaf 4968 (packHex 0 [
                0x600000000000001af3553e35f0598,
                0x15f91fba17417c00c44b0e0801d475a7ddde013cabc80010,
                0xb4404009e5950ae539e70e0600830003d1a139b63dd15ea2]))
              (.leaf 4969 0x25c47881867d94804))))
        (.node
          (.node
            (.node
              (.leaf 4970 (packHex 0 [
                0x20000000000006fe09004c0f96236719cc79f45,
                0x586f10650ca203800000000000009142d453ad65d74d1289,
                0xd684c047e01ed183860000000000000002977a2849e4ce29,
                0xd141790174004b302850026bb2ab91d23bb202c0005bb102,
                0x11ec6d4e0f001f062000006f8614009545d0b98d70ba85,
                0x6020a002756127e5acc26aa700880005d8ebd382b9ccca32]))
              (.leaf 4971 (packHex 0 [
                0x80000000000000,
                0x2e23fce43299733b162ebf616c17080bada8e0c17f6b6fbf,
                0xd2e3dfe2b80300006440a0800739f3e9adc3c3ff8600001,
                0xac304000c5b58f22859ea0b740840002be703871db971138])))
            (.node
              (.leaf 4972 (packHex 0 [
                0x40,
                0xc1b89ead88de1233c0004a2203000b2adbcb5f2e20c13e]))
              (.leaf 4973 0x40002d207c52cbcabad16)))
          (.node
            (.node
              (.leaf 4974 (packHex 0 [
                0x8000000000000293d81994c5,
                0x818d477e854e86506a803b6ec38100298ab0b8c3de9fcede]))
              (.leaf 4975 (packHex 0 [
                0x80000000000c5cf98fda3d72,
                0xdd2b0008166d9121aba25a2b440100089794ca06abca57fa])))
            (.node
              (.leaf 4976 (packHex 0 [
                0x16ddd0,
                0xceb26d428be3e5201b60062c43010003e87a7c5b8a2576ba]))
              (.leaf 4977 (packHex 0 [
                0x20,
                0x14cfa4b5b2962e4e880000a2e2010005a3eab70376b3985e]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 4978 (packHex 0 [
                0x800000000001022a1280eb76,
                0x16c0f15adb7b8bd0ff00fe70440100064676bc91a57a5e2a]))
              (.leaf 4979 (packHex 0 [
                0x80000000000000e270f16e84,
                0xe9ebdddc46c885a05aa02d6323810005bba6733eb07d2c88])))
            (.node
              (.leaf 4980 (packHex 0 [
                0x49cf09377dc1f475a013002780073,
                0x54502000dd8ef6edb8baa522c102000b3fd33123e1454124]))
              (.leaf 4981 (packHex 0 [
                0x300000000000000a6a2066,
                0x984c65f19f4ec70358012d983030002f30c5fd11a1bfc7c]))))
          (.node
            (.node
              (.leaf 4982 (packHex 0 [
                0xc00000000000092,
                0xf24ef15d185534821996be27c31f82a61910140000000000,
                0x636aa2f67c3ffa98f3813c0b48038e20c1010d55163a,
                0x48d0fd6fce80288004c58a0c002c3024026e53496d380003,
                0x303060028a4551ab15b08ce3810600024473f9b843ddaba2]))
              (.leaf 4983 (packHex 0 [
                0x471df77fd5c8bfffe844802ec0098,
                0x5c50200661f057786c768aeac1020009e61e76a61807a992])))
            (.node
              (.leaf 4984 (packHex 0 [
                0x1b58b0,
                0xc447a58aa40807201a0005ad630100426b978de62faf6306]))
              (.leaf 4985 0x10070fbb4372e8527279a))))
        (.node
          (.node
            (.node
              (.leaf 4986 0x66187cd9adb64777c)
              (.leaf 4987 0x8d1a060a918718f4c))
            (.node
              (.leaf 4988 (packHex 0 [
                0x40,
                0x19dfc68c02d7ca9d524000e48203002546bb2a8b8ad08128]))
              (.leaf 4989 0x1000565d2a176e1fc68bc)))
          (.node
            (.node
              (.leaf 4990 (packHex 0 [
                0x1aa1d2,
                0xd1cec0bd0517f9601a6005ce43010003714ff49cff75295a]))
              (.leaf 4991 (packHex 0 [
                0x300000000000240d649fedc17f537b40f,
                0xa0c313e1910154bd08040809d5d581cb5cf05f7c01440026,
                0x4c502000c89d63603b6637e7c1030002b9c1505d508280a0])))
            (.node
              (.leaf 4992 (packHex 0 [
                0x8000000000000004b7d2ff6b21f0d726170e605cc01db,
                0x78606005370760945ebd68a0c1050009b226fa11bb5716b6]))
              (.leaf 4993 0x256b20de776f56d66))))))

/-- Kernel-checked Algorithm 1 certificate for `4930 ≤ b ≤ 4993`. -/
theorem certChunk_077_ok : ∃ node : CertNode, verifyNode node 4930 4993 = true :=
  ⟨certChunk_077, by decide⟩

end Papers.arxiv_2406_06191
