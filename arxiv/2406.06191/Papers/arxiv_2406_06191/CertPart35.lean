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
# Algorithm 1 Kernel-Checked Certificate Part 35 (`8770 ≤ b ≤ 9089`)

Kernel-verified (`by decide`, zero `native_decide`) Algorithm 1 range-search certificates for
`8770 ≤ b ≤ 9089`.
-/

@[expose] public section

namespace Papers.arxiv_2406_06191

private def certChunk_137 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 8770 0x1014556d49fa3f85ff26a)
              (.leaf 8771 (packHex 0 [
                0x8000000000023c50b1e45d46,
                0x47f12a6a86dd8f216741c28984010002824ea0ef20a37d7e])))
            (.node
              (.leaf 8772 (packHex 0 [
                0x20,
                0x184b0446f77c443d43c0003581810002facdc91e2344773e]))
              (.leaf 8773 (packHex 0 [
                0xc00000000000000023d88d8e2d41b6acf681e02bc0087,
                0xd450a00627ea84c5f07d244681080002c9b6e39e801603ce]))))
          (.node
            (.node
              (.leaf 8774 (packHex 0 [
                0x4000000000000023ac251b36ac8ad7a1d831a076002c5,
                0xe06020010df422f023b69f90c1020016f5d82bfcd98ecc5a]))
              (.leaf 8775 (packHex 0 [
                0x200000,
                0x692975828c451eb65e1af629d1aa25a029ee208020,
                0x30edca992d7d111b0000226182000b3f8a6b05f0b7d81a])))
            (.node
              (.leaf 8776 (packHex 0 [
                0x800000000005a0d98f122569,
                0x3637336a37c18f917641e2128401000307d4dc9407e4783e]))
              (.leaf 8777 (packHex 0 [
                0x116979,
                0xc5d28b4e269c74000d6001e3e2810009907c97599b2a3e4e])))))
        (.node
          (.node
            (.node
              (.leaf 8778 (packHex 0 [
                0x800000000002c8a21048578db6d626,
                0xb90722a394531062e37900c0000000000000015dae77d678,
                0x9d4c751a16c07c001e608a0801aee4b4887071751f280004,
                0xa830400101f7c7ffefe4a1ec808400039dca96fae0d42880]))
              (.leaf 8779 0x1265d355973dc0c754))
            (.node
              (.leaf 8780 (packHex 0 [
                0x40000000000000005bfbbc4a153e7862322aa04000100,
                0x5050200842fc8d26488d6f8c81020006cf62e266703ca14a]))
              (.leaf 8781 0x1002a1748ca8043343e82)))
          (.node
            (.node
              (.leaf 8782 (packHex 0 [
                0x80000000000131139fecb15e,
                0xdc349e961bb58e2147e182aec40100024b5172edc73c11dc]))
              (.leaf 8783 0xcf8e2a0a554b5a48e))
            (.node
              (.leaf 8784 (packHex 0 [
                0x200000,
                0x50afd9fb162de08cb3ab65d911614c40f95647020,
                0x6aeca6d66d412061c00014e1820002bc62d49154bceb3e]))
              (.leaf 8785 0x254eba6b1579e0734)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 8786 (packHex 0 [
                0x40000000000000006acec1c7bd546c3ac3a1604140109,
                0x145020013217e661bdf6c49741020007d5101461c9134664]))
              (.leaf 8787 (packHex 0 [
                0x10e6e7,
                0x41f3aefc1c4432800f000244028100021b222ef1119c7e06])))
            (.node
              (.leaf 8788 0x100046bd96e36bb495ce2)
              (.leaf 8789 (packHex 0 [
                0x1c00000000000c9df480128565d7e15de14b346,
                0x208580895421c300000000000000ead91198fa5935798598,
                0x3d823800f1d618292be75913e49416333350097001a9e142,
                0x12a7f77a8f8f7f3a9b000176881000420cbfc526e4d075,
                0xf02080036e9504aa9c6e24fd00870049967b3e09019df0d0]))))
          (.node
            (.node
              (.leaf 8790 (packHex 0 [
                0x80000000000001,
                0x8fe254776efe884f78a5961ac1cc010dd70e0c1fe53d594,
                0x3a46e68ce8003780080f8a0800649ec570166f3b6aa80001,
                0xec30400153eaaf2b62a3f09180840002fd3dbc74b61c04aa]))
              (.leaf 8791 0x2e12bc86f916b91ba))
            (.node
              (.leaf 8792 (packHex 0 [
                0x40000000000000014e4c5a94de9febc55649a04a8014b,
                0x5c602000c0cd0eab4b139c078102000a97e164f15cce8abe]))
              (.leaf 8793 0x204d62f815f96394c))))
        (.node
          (.node
            (.node
              (.leaf 8794 (packHex 0 [
                0x10000000000001a11d169d896,
                0x13506f620ce187a089805af163820049987362b605cd5b0a]))
              (.leaf 8795 (packHex 0 [
                0x20,
                0x222a987680e9727b18000726201000447bb19ae400da464])))
            (.node
              (.leaf 8796 (packHex 0 [
                0x20,
                0x15f036fdd1e483625e000098420100055a07718858871c3e]))
              (.leaf 8797 0x1000725c9650f169a3aa6)))
          (.node
            (.node
              (.leaf 8798 (packHex 0 [
                0x10000000000000001f9f31,
                0x4cef03efb32ad9301f4007b9e2810004a04e04bbcbf608ac]))
              (.leaf 8799 (packHex 0 [
                0x8000000000000e,
                0xfe6946ab9289732f532bf062402b702190d0e0ca184a01da,
                0xe88393e8cf804c000d820a080010038396c4ebaa50880002,
                0xb4304002e6e278502b255774008400048f812d8b03506350])))
            (.node
              (.leaf 8800 (packHex 0 [
                0x200000000000000023f28f,
                0xdc9cd6760dc88bf020c0085742820004684e443dacad2d32]))
              (.leaf 8801 (packHex 0 [
                0x20,
                0x1e7a8f782093bf443400048220100091cf2bdec83ceb91e])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 8802 (packHex 0 [
                0x1000000000000000cfba17,
                0x13a45a37472023502a400cb743010004812b9318c8a0513e]))
              (.leaf 8803 (packHex 0 [
                0x20,
                0xb4ee718e148ac686a4000b38201000314282a8c970244c4])))
            (.node
              (.leaf 8804 (packHex 0 [
                0x80000000000037f8817f0941,
                0x507a69cb3c638a80d7e0c0b5838100024f9f58113bb05a62]))
              (.leaf 8805 0x200120dd684211805ec7c)))
          (.node
            (.node
              (.leaf 8806 (packHex 0 [
                0xc00000000000001cca95b22e0e,
                0xebcc690fd3c135008b258c080043a1e064ca3bc1ac50000c,
                0xdc40400090bfe5f76e761d7a40830006062113207740c440]))
              (.leaf 8807 0x381e57b2c450d95ea))
            (.node
              (.leaf 8808 (packHex 0 [
                0x200000,
                0x4e95a4bd004777c9d31deaf0cc0d6c0786a87020,
                0x23645a0af3160db5b40000e81820009e2591c7b8358fda2]))
              (.leaf 8809 0xbc08f558ba2f57cf8))))
        (.node
          (.node
            (.node
              (.leaf 8810 (packHex 0 [
                0x200000,
                0x4ef2581e50d8283ee1f209a085222351c4a76488020,
                0xaf7375f6f5dd7b5bc0002dc1820003f45f7fc10b9a602e]))
              (.leaf 8811 (packHex 0 [
                0xc00000000000002352e6ad5cb9,
                0xd3c70ae753c149809ae80c080042d9e8eb1e9b831518000d,
                0xd040400061b787a639fcaa21408300fdac71fac32b19c77a])))
            (.node
              (.leaf 8812 0x29cfb2eaedaca0b20)
              (.leaf 8813 0x2000249fe7c1d48fff748)))
          (.node
            (.node
              (.leaf 8814 (packHex 0 [
                0x1000000000000015b8dd23,
                0x70ca85bb973a50b051a0261ec3010004e220fe88261ad9d8]))
              (.leaf 8815 (packHex 0 [
                0xc00000000000000348201b4428,
                0x2cb40d0f5b40bd003d5d8c0800555a2ff112bf459cc80007,
                0x743040017a551d673422a233c0830002b5c95cd08d46ac28])))
            (.node
              (.leaf 8816 (packHex 0 [
                0x400000000000001043d8cb76694c9de95b552078802e1,
                0x3c6020025cd14992522be0010102000387c6add72658e49a]))
              (.leaf 8817 0x25fcb76872d1693be)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 8818 (packHex 0 [
                0x80000000000057101123e762,
                0x3a38fe638c0b8b00e6c0d765c3810002d38d7a2f806e4e54]))
              (.leaf 8819 0x66a5bdb1081ccdb9e))
            (.node
              (.leaf 8820 (packHex 0 [
                0x80000000000083c5c0567373b0290e,
                0xfecde1e2fc40d0416780e0c0000000000000005d03d16a29,
                0xb5607ddc53c0668016460a08000884074dd9ed725f280003,
                0xc8304000fd349a839967b99f4084000370fc13ef505936c2]))
              (.leaf 8821 0xa787bf7f33a141dea)))
          (.node
            (.node
              (.leaf 8822 (packHex 0 [
                0x4000000000000003582c521b257eee24ed17e06840242,
                0xa8602001ebbbb374db9c1b3a01020002bb41095e06f59722]))
              (.leaf 8823 (packHex 0 [
                0x200000,
                0xf67576bab618e241b8061d7917a1fc01f9b0c7020,
                0x22dc61f2b3667c6d940001dc182000bc5b187015b861196])))
            (.node
              (.leaf 8824 0x31facd15c2971ea6e)
              (.leaf 8825 0x10015993365b666a86e6a))))
        (.node
          (.node
            (.node
              (.leaf 8826 0x3ecedfc22ae7a9122)
              (.leaf 8827 (packHex 0 [
                0x10000000000000014fb30f,
                0xbf51097fbacad2f01f4007bc8281000240e5d980f67a69d6])))
            (.node
              (.leaf 8828 (packHex 0 [
                0x893610316ad0cc14eda880298007c,
                0x805060012e6e045822d5d6e40105000cc083894fe1496af0]))
              (.leaf 8829 (packHex 0 [
                0x33881d,
                0x6d395522f117f60140003a88284003696ada111f3d66676]))))
          (.node
            (.node
              (.leaf 8830 (packHex 0 [
                0x8000000000004e8504c0b258,
                0x47db611651848b80f5a0ef07a38100025d2c9804e5cb1e52]))
              (.leaf 8831 0x3f0610907149ad644))
            (.node
              (.leaf 8832 (packHex 0 [
                0x140000000000037ac42bdb561e6928c,
                0xb94678e2b037a032adf0e200000000000000022947b3b60c,
                0x20dc803065c0908027398c1801c70a0585216649a778000f,
                0x2c40c00db4b7532e79a69ae1410b0010d0adc4f612aa5910]))
              (.leaf 8833 0x7d0f7263a6da17300))))))

/-- Kernel-checked Algorithm 1 certificate for `8770 ≤ b ≤ 8833`. -/
theorem certChunk_137_ok : ∃ node : CertNode, verifyNode node 8770 8833 = true :=
  ⟨certChunk_137, by decide⟩

private def certChunk_138 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 8834 (packHex 0 [
                0x140000,
                0x90b136d57f85a21d18b276c6448d0de9141d7e2020,
                0x92d916cd75fd8e01bca6781f700c5b4181,
                0x80928f2de49b1b36e2960003cb88080056b3ce0d0311758a,
                0x40204000dfccad12db802f94c0850004c56fe0cfdee6419a]))
              (.leaf 8835 (packHex 0 [
                0x2400000000000cbd6a3dc735,
                0x73fccc3042f8546d89c30b2613204000000000000066d4b0,
                0x43efdf43a678c85286706d803e46e387000000000000000,
                0xeea32da0504ec39d0fcdb026600adf0306238a19c4cf6126,
                0xfdbf5400d6001e5c285002d4e50fd66a2d6a0a20002a6102,
                0x80156e50895b50086c5f00003b06140032d8c24c74ebb7b7,
                0xd820a008b3f868f04f03bd73008900055154de442a8f9672])))
            (.node
              (.leaf 8836 0)
              (.leaf 8837 (packHex 0 [
                0x100000000000000,
                0x724375ae8a456a54e68a32a19c1b680f9228e18665034c0d,
                0xef469e913380358007970a1400012d9a8a27a5e20ed80001,
                0xd830a001f4437c6f9f9dcc44c089001372726e860001f5de]))))
          (.node
            (.node
              (.leaf 8838 (packHex 0 [
                0x10000000000000026fff730f8e9,
                0x62980b0dacc0fb8062e00c0c0d8e4f7c1d19e18920b8001e,
                0x5c4060106317a6d5aff83e9e010400023718e3a490cb8112]))
              (.leaf 8839 0x86f55302071d219be))
            (.node
              (.leaf 8840 (packHex 0 [
                0x14000000000003b4c8e6fe39839fdca,
                0xc95d9262b037a832b5c8e200000000000000064b7bf67e5c,
                0xbe36e77f23c09080273e0c1800d0fd8a18abf46f8848000f,
                0x2c40c003a93ed6e9e63af830c10a00037820eb808649ca72]))
              (.leaf 8841 (packHex 0 [
                0x102ddf,
                0xe1b36a2038a017400cc001bd62810002f91cfa9cea10d4bc])))))
        (.node
          (.node
            (.node
              (.leaf 8842 0x2eb8a64f8fdc9783e)
              (.leaf 8843 (packHex 0 [
                0x200000,
                0x1e81c4e0110249d8d9f2e313f123637e8511a0c8020,
                0x13fce5c50a59f7e2280002fc18200078616e9695e15c760])))
            (.node
              (.leaf 8844 (packHex 0 [
                0x8b65e4ec6e8b805033ea00298007c,
                0x9c506001b74e4184829bfdd44105000b2cd9a1305caa29d6]))
              (.leaf 8845 (packHex 0 [
                0x3000000000000028dc6d13,
                0x5b699d87c9186330566029e1a30300026d242aa5ca9a0612]))))
          (.node
            (.node
              (.leaf 8846 0x3a3951ca24e5b811e)
              (.leaf 8847 (packHex 0 [
                0x20,
                0x27b23a301ef33823000005e420100028c909e96adc349c6])))
            (.node
              (.leaf 8848 (packHex 0 [
                0x20,
                0x4e5abfcd451207cb08000940201000a666cc6776485d77a]))
              (.leaf 8849 0x2ebd36608d60d38b8)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 8850 (packHex 0 [
                0x20,
                0x6b2939e47b766bbac0005862010002467896b6d0ec2bb2]))
              (.leaf 8851 0x50db745027e99e96c))
            (.node
              (.leaf 8852 (packHex 0 [
                0x400000,
                0x3c42ee43c3ab79eb7cf3fdb33180207820cd0c7040,
                0x26bc8b56b7e43728180001e61840002ccdd7d36dff435e2]))
              (.leaf 8853 (packHex 0 [
                0x3000000000000001b3d156,
                0x832b212739a2eff03600132aa30300066668c5f21daec2f6]))))
          (.node
            (.node
              (.leaf 8854 (packHex 0 [
                0xc0000000000000120001bf84e9,
                0x3e55f99e240eb00583f0c0800a661b0fa0debb6c5080009,
                0x7c40400027318c010e093799408300026e02b371d0602be0]))
              (.leaf 8855 (packHex 0 [
                0x20,
                0x607bc7419751f57a6734ff820d00d41a181,
                0x80e030718aca2c3a7c420004000808002168986614057a18,
                0xe82040001c27286d390293c4c0840002db95d5b9b955544c])))
            (.node
              (.leaf 8856 (packHex 0 [
                0x10000000000000003345db,
                0x560cf9238a5cf2b02380098863010002936ddf1ed174df1e]))
              (.leaf 8857 0x5c87e34332515cbf6))))
        (.node
          (.node
            (.node
              (.leaf 8858 (packHex 0 [
                0x16e80b,
                0x29d75f88a12ab6016a00485e2810007d0fb14f73411401a]))
              (.leaf 8859 (packHex 0 [
                0x1000000000000003f88416,
                0x5aa6f93bfd8e93503c0016d8a3010007726b4efdb59f36d2])))
            (.node
              (.leaf 8860 0x10003da69cba9ed09c462)
              (.leaf 8861 0x100040c533f912ccf7652)))
          (.node
            (.node
              (.leaf 8862 (packHex 0 [
                0xc00000000000002c0ac7e888c8,
                0x43e1b4bd22c1460098600c080029c4808cab10ec4998000d,
                0xa84040002510cf75098fc1fb4083000822673935d06a2a02]))
              (.leaf 8863 (packHex 0 [
                0x8000000000003e6a4ef7e085,
                0xab90afb9010c89f0c840aa0ee381000283d5410eabec5bd8])))
            (.node
              (.leaf 8864 0x10002baa656bcef681eb2)
              (.leaf 8865 (packHex 0 [
                0xc00000000000002dff4b70fb38,
                0xfe5620f279c13a008eef0c080050a3e2dcac5762ee48000d,
                0x1840400063f30b7996f2f644c0830002d68233ca16b019d6])))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 8866 0x1115d3a996757e43ae)
              (.leaf 8867 0x32cee2f212c085b2e))
            (.node
              (.leaf 8868 (packHex 0 [
                0x10d81d,
                0x608a11147a8bbf000ea0022ba2810007703d1fa5802552a0]))
              (.leaf 8869 0x70ae1bdc81f9e9706)))
          (.node
            (.node
              (.leaf 8870 0x58e618a77464ad792)
              (.leaf 8871 0x249118fda18beba0a))
            (.node
              (.leaf 8872 (packHex 0 [
                0x2000000000000020357d69,
                0x2e676210e2352130526026bc430200046c317fa753f78004]))
              (.leaf 8873 0x41de175850aecf2a98))))
        (.node
          (.node
            (.node
              (.leaf 8874 (packHex 0 [
                0x200000,
                0x6509c886e69941055c54ad4b1741f1c1e8cf87020,
                0x3d462c54e61742f42c0001d41820005685646905a774256]))
              (.leaf 8875 0x2a8dd9551f035861e))
            (.node
              (.leaf 8876 (packHex 0 [
                0x200000,
                0x574bf76ffdb4a9599206b277130177c131d7c7020,
                0x1da751e465c96c2aa00001721820003615a984491086282]))
              (.leaf 8877 (packHex 0 [
                0x300000000000000acd55db,
                0xee6a8124263512703c2016e7830300095d94a2e207906c54]))))
          (.node
            (.node
              (.leaf 8878 (packHex 0 [
                0x80000000000009ff94b41daa,
                0x1b13d321365f86f0788048f8e38100031e7b4e161886920e]))
              (.leaf 8879 (packHex 0 [
                0x80000000000003ede80f32b4,
                0x2a54c4e86b3f87f092e06580a3810006a76ff91d339ce53e])))
            (.node
              (.leaf 8880 (packHex 0 [
                0x45780761cc0da7b0fc5a40234005f,
                0xb4502000afdc8b96229c9041c1020002121460e6244777aa]))
              (.leaf 8881 0x2ec64eb7de78f3e26)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 8882 (packHex 0 [
                0x24776b,
                0x86f5b9bcc72cbe201200031302820002583cb98c7160c51e]))
              (.leaf 8883 (packHex 0 [
                0x1c000000000010580182d6fa2f91b258c59a7c6,
                0x2086508acc21c3000000000000011f043176d21f18ca55f2,
                0x1a823b00f3fe182a5abc97ce02db4b032a60097001ace142,
                0x33f858596bb888c473000178881000aba1b1c25edbfd9d,
                0x102080040ac4589c2bbd0b5c40870002c2534ffa3fb1f3d8])))
            (.node
              (.leaf 8884 0x100045c0da19f4dab2298)
              (.leaf 8885 0x5000308c1ed4f023697ee)))
          (.node
            (.node
              (.leaf 8886 (packHex 0 [
                0x800000000002405585c13f31,
                0xc853e93810148ca116a126d8040100031f692988864cd966]))
              (.leaf 8887 0x1064f357b1bb7f6546))
            (.node
              (.leaf 8888 (packHex 0 [
                0x140000,
                0x288663805c113f32df37da8542c990f931849b92020,
                0x49d025bb74f8138cff4d6f822700e5d6181,
                0x81a24ceadc3e93c0103800043f0808001dd418f4807373dc,
                0x682040006828b13a164fc34a0085000b761ccb47d09ae7be]))
              (.leaf 8889 0x4bb896b83e41b6c86))))
        (.node
          (.node
            (.node
              (.leaf 8890 (packHex 0 [
                0x800000000002ec8b5bd3db4efebfea,
                0xe1561f640862208281c100c00000000000000283917011e4,
                0x75cb7f9fabc08c8025628c08002041bf9156d03908f80005,
                0x58304000dc4f225869fd9342c0840004d935a503746d481c]))
              (.leaf 8891 (packHex 0 [
                0x1137ea,
                0xa200e1085036aa00e8002290281000340aae321ca9ba5bc])))
            (.node
              (.leaf 8892 (packHex 0 [
                0x400000,
                0x11b56d90c306550461070df6971fe303c3f6e508040,
                0x20a109a5cd1f574fac0002a218400026b537d4f6f8af6da]))
              (.leaf 8893 0x10005f9d1fb55b727fe84)))
          (.node
            (.node
              (.leaf 8894 0x2335cb77f6a6e0372)
              (.leaf 8895 (packHex 0 [
                0x4000000000000002877d75829ea0bb7cca306042c0113,
                0xb4502001bd8292acb9e7a2ad010200052bce754733b62336])))
            (.node
              (.leaf 8896 0x10002536eb16fe1c6599a)
              (.leaf 8897 (packHex 0 [
                0x20,
                0x1aa25a8397307c0557c0015902010003d1fe9a33ce079126])))))))

/-- Kernel-checked Algorithm 1 certificate for `8834 ≤ b ≤ 8897`. -/
theorem certChunk_138_ok : ∃ node : CertNode, verifyNode node 8834 8897 = true :=
  ⟨certChunk_138, by decide⟩

private def certChunk_139 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 8898 (packHex 0 [
                0x100000000000001850010f,
                0x41a47e231a75ddf060c0329b6301000b520a0d03c27cde52]))
              (.leaf 8899 (packHex 0 [
                0x80000000000079cb1c21ccc861ce3b,
                0xf456b23d85bb874a2e900c0000000000000009eb800364c,
                0xd7269ff08ac08580225c8a08005f9c1d33621c11e0180005,
                0xc30400094de4d8472e3a39fc084000492eb421c8a393852])))
            (.node
              (.leaf 8900 (packHex 0 [
                0x60000000000000cf3785bc8561579,
                0xd2be4ec618419080d6850e08008170afda2a98e80f580011,
                0x28404000b4e7b47362ba3fb0808300069867eaeb813cec3e]))
              (.leaf 8901 0x200052b39c66445bc0392)))
          (.node
            (.node
              (.leaf 8902 0x2be32e58a5441caa0)
              (.leaf 8903 (packHex 0 [
                0x20,
                0x17b280cf8b20f69bec00036e181000249e5c00798e53062])))
            (.node
              (.leaf 8904 (packHex 0 [
                0x4000000000000000545da84bd0816926ab0e604f0016b,
                0xc4602001bdaece490d58a9b84102002d940c3fed288a9e0a]))
              (.leaf 8905 (packHex 0 [
                0x400000,
                0x7b7a530aa7442185691f901ea7222352c4a9b2c8040,
                0x24ad12829eae4936600002dc18400167fcec1749e8aead2])))))
        (.node
          (.node
            (.node
              (.leaf 8906 (packHex 0 [
                0x40,
                0x2c1b2fb3e803b70a8000356183000480efa184707e2b10]))
              (.leaf 8907 (packHex 0 [
                0x100000000000000119afe0,
                0xffad715d7286fb7033e011f6430100037e4628ff589935ea])))
            (.node
              (.leaf 8908 0x10002e391b48ad96f647e)
              (.leaf 8909 (packHex 0 [
                0xa00000000002ae2a54f1bb6d9b8e9a,
                0x8c315063f05f087bb08101000000000000000c16e743f86b,
                0x4005a00ec740dd8050108c0c06841fd4c2593eb798080019,
                0xe840602c9dffa37e4d79d1b941050016fde7b41b6205f2f6]))))
          (.node
            (.node
              (.leaf 8910 (packHex 0 [
                0x200000,
                0xf7e534d062a5ff21faf0748313c18b414cf107020,
                0xd7a6a01d4549e03e4000182182000224b5ed6fc56abaf4]))
              (.leaf 8911 (packHex 0 [
                0x8000000000000d0e8bf0181c,
                0xbe2d08e10d1b87808660577fe38100083c506d433e386fd2])))
            (.node
              (.leaf 8912 (packHex 0 [
                0x80000000000006,
                0x178b7f49c2e7c65d5035bfe21827601c8338e0c0c8befa79,
                0xec51d7319b8046800bf20a080047742ba410d993cdd00002,
                0x80304000e07d8196867e9c24008400028ad1720d10fe5bba]))
              (.leaf 8913 0x345a5068d213dfc52)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 8914 0x34fba7a54c6d83b8a)
              (.leaf 8915 0x18285910507a338364))
            (.node
              (.leaf 8916 0xc118d42912dc8edea)
              (.leaf 8917 0x200023b2c5e8f702472fa)))
          (.node
            (.node
              (.leaf 8918 (packHex 0 [
                0x20,
                0x63a22138ab4035c7a4000972201000258933842735d5716]))
              (.leaf 8919 0x70c555f9c0af07dbc))
            (.node
              (.leaf 8920 (packHex 0 [
                0x80000000000267f0c98f7faa5f4384,
                0x964fc5239c547065a10100c000000000000000ff1a0b82f1,
                0x279ed18dfec07d801efc8a08008b5c6fa2d6b489cf280004,
                0xb8304001a3d9fd33171f7d334084001f49aa1997c0126bba]))
              (.leaf 8921 0xaf0a0d63c3fbb863a))))
        (.node
          (.node
            (.node
              (.leaf 8922 0x45787b0910044d6de)
              (.leaf 8923 0x27242c51a3a4cafa4))
            (.node
              (.leaf 8924 (packHex 0 [
                0x20000000000000040d1813,
                0xcc66f8c799bf1bd03d6017bd63020005bb60749ddd8bac34]))
              (.leaf 8925 (packHex 0 [
                0xa00000000000012f4478ec138252b0,
                0x2845d9a2382ac820b978e10000000000000000c26bdaa9f9,
                0xe488284ce8c075001ba20a0c0032aac8e962683c8b28000b,
                0xa84060028dc6e07ad7390635810500065834ed32cef09df4]))))
          (.node
            (.node
              (.leaf 8926 0x31f66e10736d634d2)
              (.leaf 8927 (packHex 0 [
                0x10000000000000006e0f6c,
                0x9213190378fbd07024c00a2063010002ad9b127ffd65f262])))
            (.node
              (.leaf 8928 (packHex 0 [
                0xa00000000004bda04719aefc00c1f8,
                0xb58c18641463d8865bc101000000000000000c2185d5d903,
                0xc81c6dcbbcc0e68055898c0c02ee901a3a5d7fd049d8001b,
                0x384040015668ee3ce32f9982c1050003e729c249b10b6874]))
              (.leaf 8929 0x3e61c6211a5520bc6))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 8930 (packHex 0 [
                0x20000000000050193d5455e30f2695d20c6ff47,
                0x30a760c830220380000000000004a69af6f174abef7612d9,
                0x1086206620375fa38600000000000000041776dcc05f7445,
                0x16420b01f2007a882850518bf3db858d405cb32000879102,
                0x13ff1a6440494e2d280000960610002759b44edf8bf784,
                0x382080006da5fce49f410c7d40880002cc802d637929cebc]))
              (.leaf 8931 (packHex 0 [
                0x80000000000006,
                0x59fa7bfa25415893fd7a84e1e822c0172290e0c364442a82,
                0x5392b2e20b8040800a360a080049ce3bfe23f24cdcf80002,
                0x4030400205c7917c2185b8380084000578cc6dea44c72a46])))
            (.node
              (.leaf 8932 (packHex 0 [
                0x20,
                0x318dcd05cb31fe1626b375823400ef39181,
                0x81f2634ab020f6b37d0d0004600808005594d4f15709d6de,
                0xe020400093a6c66ec80041acc08400070ab3499872bc8606]))
              (.leaf 8933 0x10002f7c9616e8fdb6ee2)))
          (.node
            (.node
              (.leaf 8934 (packHex 0 [
                0x1b4cde,
                0x13214efbd114018019a0058e62810002655d38a7833a6638]))
              (.leaf 8935 0x31439a9550e623320))
            (.node
              (.leaf 8936 0x10002c97007baf08d1fa8)
              (.leaf 8937 (packHex 0 [
                0xa0000000000001,
                0x9e1a2660718832e8cc0172e1dc2148158b98e12e3e599588,
                0xbb59c6f282005f8013c78a0c000e7e1fc60d8a4cbbe00009,
                0x14406001660c1877471e95ec41050002c0b488c5e8d3ddce])))))
        (.node
          (.node
            (.node
              (.leaf 8938 (packHex 0 [
                0x1000000000000421f53927c7d,
                0x8532800610218900af0087e023820002fb7dc37c049ba228]))
              (.leaf 8939 (packHex 0 [
                0x1000000000000000299732,
                0x9a2b655793e222501bc0065402810002bfac4da16d5000a6])))
            (.node
              (.leaf 8940 (packHex 0 [
                0x40,
                0x7ae5af6f8bcc05e0640009f6203000abc85bba4b17d2646]))
              (.leaf 8941 0x6ad5be2cf19af9740)))
          (.node
            (.node
              (.leaf 8942 (packHex 0 [
                0xc000000000000043ae75e43e15,
                0x8ccc38c60bc1140073748c0800349e94348b3f93dab8000b,
                0x584040044969d43c56bc167ac0830002841523680e53ad14]))
              (.leaf 8943 (packHex 0 [
                0x200000,
                0x2c40a6d5f50b793443e6996512015e010fc787020,
                0x183fbd2791fcef090400015c182000287cd23be149a90a4])))
            (.node
              (.leaf 8944 (packHex 0 [
                0x200000,
                0x695f49adc85cb10d545c2c50c20c9406c1bc7020,
                0xc33144fb6da3fcd6c0000dc1820003ac9e79ae74b8da64]))
              (.leaf 8945 (packHex 0 [
                0x40,
                0xe6de55996efb0126e800097420300023fdbd673000f078e]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 8946 (packHex 0 [
                0xc00000000000505,
                0x5f94802ad1557cc163855a31042f8450738e140000000000,
                0x57f79cecde382189ce4be5fc0e40054098c1029007c137,
                0x8d402cc40180308006648a0c014319943610021aab280003,
                0xe43060007ed463192a5a1ae00106000672d8e5e8a90f426e]))
              (.leaf 8947 0x24a8688ac4e6b1a2a))
            (.node
              (.leaf 8948 0x1000e8f43747d06e41f12)
              (.leaf 8949 (packHex 0 [
                0xc000000000000007ea47a997b18b3e1fdb40a0518017f,
                0x9860800478de694f3aa79affc1070002816dd5d1dcc939b6]))))
          (.node
            (.node
              (.leaf 8950 0x23e2043cf020bfb1b6)
              (.leaf 8951 0x3eab90a280f646302))
            (.node
              (.leaf 8952 (packHex 0 [
                0xc0000000000000112e6b26af85,
                0x634ebb6395c109806c138c080025da9d390c58c6ba58000a,
                0xdc404000a29233ff7a8d1baf00830004a3d5ef055d90aeea]))
              (.leaf 8953 0x2c7a2355a7e195f3e))))
        (.node
          (.node
            (.node
              (.leaf 8954 0x2294c50ffc46f97cc)
              (.leaf 8955 (packHex 0 [
                0x158f2b,
                0xa8cdd38227b5a12013e003a282810002001462cb2519f1ba])))
            (.node
              (.leaf 8956 0x13780b484f91b8b592)
              (.leaf 8957 (packHex 0 [
                0x800000000000a7,
                0x65513720381bab1c230e3623704ec05a780100eb3c1d55ba,
                0xeeb7144a1d8077001c648a08003a5d19c025cad027600004,
                0x74304004da0c3e4c4cb07176008400029656013b01dfb626]))))
          (.node
            (.node
              (.leaf 8958 0x3ff3a9d252f4ff4aa)
              (.leaf 8959 0x31b90b3fc8d56e6aa))
            (.node
              (.leaf 8960 (packHex 0 [
                0x800000000000001ad7d64eb4b7b56ececfa7608b803ac,
                0xb06040087bf6c8e99782a4dc41050009c63ca7b8b925c0cc]))
              (.leaf 8961 0x3baff7f36d80f4262))))))

/-- Kernel-checked Algorithm 1 certificate for `8898 ≤ b ≤ 8961`. -/
theorem certChunk_139_ok : ∃ node : CertNode, verifyNode node 8898 8961 = true :=
  ⟨certChunk_139, by decide⟩

private def certChunk_140 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 8962 (packHex 0 [
                0x800000000004d6823473f0b81a87b0,
                0xdfe6f23d85c307599b100c0000000000000008971b35b5f,
                0xf4cc108b20c0860022908a080006ae41c1845c7251780005,
                0x14304000ccafe51af62d9b56c0840007209459fa81108d7c]))
              (.leaf 8963 0x8917b9df858d70334))
            (.node
              (.leaf 8964 (packHex 0 [
                0x487aeb89deb684038426c02740071,
                0xcc502004fea0c436183a740301020004402cd3ec4e2430c6]))
              (.leaf 8965 0x2000a7855f3bea3e8fe12)))
          (.node
            (.node
              (.leaf 8966 0x6face5b170ffd659c)
              (.leaf 8967 (packHex 0 [
                0x200000,
                0x54676892ed8c188de59691b0be0c20065a087020,
                0x9246dc3c0c41f01280000d4182000644e9612ea0406526])))
            (.node
              (.leaf 8968 (packHex 0 [
                0x10000000000000002238fc,
                0xfa7bd1fb329519702be00d91c301003872ca4a134d3f4296]))
              (.leaf 8969 0x285e128e1b2c7d1f8))))
        (.node
          (.node
            (.node
              (.leaf 8970 (packHex 0 [
                0x80000000000015,
                0x55d5599e6a021186408adf21dc2138157bf0e0c3f6bc7435,
                0x766119b440803e0009a88a08000c36a969b9946d88380002,
                0x28304001d8a996a67fbd2dfbc084000213e634892838dc2e]))
              (.leaf 8971 0x850180737f0702b686))
            (.node
              (.leaf 8972 (packHex 0 [
                0x10000000000008709849604fe,
                0xa72394ed2cd8b20eae0dde0c382000f5b20c19ced863cca]))
              (.leaf 8973 (packHex 0 [
                0x200000,
                0xffb54a1127e60b6c7aa59b75f1fc30043ef4088020,
                0x31abd6a2949a8449f00002a0182001ee2800429f2f3e1d6]))))
          (.node
            (.node
              (.leaf 8974 (packHex 0 [
                0x20,
                0x388f1527b7bc2938e00008bc2010006fdf1c939cbaec812]))
              (.leaf 8975 (packHex 0 [
                0xc0000000000000262d31c10646,
                0xac0f13a8f9410e006f0d0c0800284c50d1b190509750000b,
                0xc40400098fdd8099c4d77b300830002868fc42e7e1f5fde])))
            (.node
              (.leaf 8976 (packHex 0 [
                0x60000000000000fbb9bb21ef15f74,
                0xa3bd688618c19b00dffa0e0800b04ba8d89ce05714c80011,
                0xa44020002611509dca37efb7008300024367e6de4f60e716]))
              (.leaf 8977 0x218f6256286d3fe76)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 8978 0x9df1ea02ce63796c0)
              (.leaf 8979 (packHex 0 [
                0x49474ca9fa7112c4a85f40298007c,
                0x6050200139aef4928f6cec28c10200035787d558204afd7e])))
            (.node
              (.leaf 8980 (packHex 0 [
                0x1000000000000000ca2f51,
                0xbbb1fdac004b27f025e00a9a63010003525ff197041bae1a]))
              (.leaf 8981 0x1000366eff42712511734)))
          (.node
            (.node
              (.leaf 8982 (packHex 0 [
                0x200000,
                0x227bcbe7da31ba1918302cdf0ec10680a83207020,
                0x10639585e341280a140001121820003c1c99369d56a36a4]))
              (.leaf 8983 0x548ad326b46ae506c6))
            (.node
              (.leaf 8984 (packHex 0 [
                0x80000000000017ef196de4a7,
                0x3184d1a8c53c8d1124413f3ec40100090a3cfd24d67d4e7c]))
              (.leaf 8985 0x84a5fa79df11a01c6))))
        (.node
          (.node
            (.node
              (.leaf 8986 0x26f47cbf70c138d5e)
              (.leaf 8987 (packHex 0 [
                0x1c0000000000f,
                0x65d457f8b3157e32ad49cbe347b8b8e0ec5a120300000000,
                0x18a99b0a1e831d786f2949b82ef0180f41828000000,
                0xaf57fd0365093a46329780be00272f1420027fb,
                0xf2e1cba5e6df490001fe8810003114a9b50f6dc68fa80001,
                0x9c308000c43607e003bc6f66808700023511174f595b3754])))
            (.node
              (.leaf 8988 (packHex 0 [
                0x400000,
                0xde4e70ef13291e486d26e5b0d60e500862987040,
                0x61526a9fb8d017e180000f418400065561b0ff26456eec]))
              (.leaf 8989 0x1001770c0d414fff6f40c)))
          (.node
            (.node
              (.leaf 8990 (packHex 0 [
                0x5ae43ac28271a481eee6402d80091,
                0x1c502000b4ab2ffd6324d4154102000727026ee2af303e02]))
              (.leaf 8991 0x2cc5a231554e51276))
            (.node
              (.leaf 8992 (packHex 0 [
                0x400000000000001167507d7d03808c5953a72090403e1,
                0xe86020001f59e4c090fa3d09010200027e6b3767e36fa788]))
              (.leaf 8993 0x2a1a5a13fcc1a7c82))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 8994 0x401cf4427af7adf9e)
              (.leaf 8995 (packHex 0 [
                0x80000000000001cade58107b,
                0x67ee4e1bf6b5865069e03ad8c3810002553e414f9568e332])))
            (.node
              (.leaf 8996 (packHex 0 [
                0x40,
                0x1c2ce166f0d5691c1800049a20300023874ca57753c7812]))
              (.leaf 8997 0x10002c4535c6a34d0d156)))
          (.node
            (.node
              (.leaf 8998 (packHex 0 [
                0x800000000000366af57fc3b2,
                0x7bc4477ad6e38a00ca80ad4223810007955235ad38996204]))
              (.leaf 8999 (packHex 0 [
                0x100000000000000657dae0,
                0x124fab3162c81fb046401db6a30100024c3cbc952b364f7a])))
            (.node
              (.leaf 9000 (packHex 0 [
                0x4000000000000000b3f9c9f0d6565b9ade7a60488013b,
                0x446020009502477df299c85101020007e8436b1f65097998]))
              (.leaf 9001 0x8be940ec93dd7f29e))))
        (.node
          (.node
            (.node
              (.leaf 9002 (packHex 0 [
                0x1097d1,
                0xfb5153ba29f9092010000286a281000be5dec43b7ea0078e]))
              (.leaf 9003 (packHex 0 [
                0x200000,
                0x1d847379bfbcc17b96364bd37924c3ae8587f9c8020,
                0x185be3bbeb935ee7a800031c1820035d6bd07dbc7c646aa])))
            (.node
              (.leaf 9004 (packHex 0 [
                0x40,
                0x2646c4131ed2de882800045e2030005793ebc0300b713de]))
              (.leaf 9005 (packHex 0 [
                0x600000,
                0xd01e6b89b5c7b48869dbfe1b142196015c0047060,
                0x5c9d44db9365275a2000018a1860002ee6b797077221ef8]))))
          (.node
            (.node
              (.leaf 9006 (packHex 0 [
                0x180000000000,
                0x1d914927bce1838d3d073e33c5406bf0606871c28000000,
                0x154814db831124c6963e23817d007c951821de75d,
                0x7bd24688f45061000507880c001895006309bf783dc00003,
                0x403060020033fe20c69f44c84106000256ea8929664da076]))
              (.leaf 9007 0x1be8d23e5c3b327a86))
            (.node
              (.leaf 9008 (packHex 0 [
                0x200000,
                0x6d0b83152fb25415808cbe1071c028402ee7308020,
                0x4a431ec6858b45528000244182001269cba46d1468ef62]))
              (.leaf 9009 (packHex 0 [
                0x20,
                0x15055f53728b1900234000e222010002d67abf6997492228]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 9010 0x10008456bee8c39f01816)
              (.leaf 9011 0x9bfe81de5e002fd6c))
            (.node
              (.leaf 9012 (packHex 0 [
                0x800000000000a788a6ca85a7,
                0x33c3b2f32cda8b00e600d62f438100023737695c4a79a1fa]))
              (.leaf 9013 0x2147cbac88027310a)))
          (.node
            (.node
              (.leaf 9014 0x68a15c0777fc33556)
              (.leaf 9015 (packHex 0 [
                0xc0000000000f195,
                0xeb03c0389599ab0030b8be49074b0ae29510140000000000,
                0xf961ca918927ca9002f301416a80b5af0c105082c782d,
                0x7a743148470046800bd88a0c0039d8723bc7865f84880006,
                0x2c306000e5117a2fded7fb31c1060011a75c64d0b29b19ce])))
            (.node
              (.leaf 9016 (packHex 0 [
                0x115073,
                0x4b1f4705982c5e801040029ac2810003c99f059c2979ad6e]))
              (.leaf 9017 0x3b8b184d3a164187a))))
        (.node
          (.node
            (.node
              (.leaf 9018 (packHex 0 [
                0x4000000000000024386c4c65336eff5b51f2608c803b6,
                0xcc602000a7609102a7154936c10200ce61dd4e33308d38c2]))
              (.leaf 9019 0x391fe9bdd06b9374a))
            (.node
              (.leaf 9020 (packHex 0 [
                0xa00000000000347562200b98734f0f,
                0x7918fda2502d58241060e10000000000000001ddffae8e26,
                0xd39f85f13c07a801ddb8a0c055b3dff30a930664a58000c,
                0x5c406000ebd7b9b6d74ed3a8410500079ca01c84ddffd048]))
              (.leaf 9021 (packHex 0 [
                0x240000000000001dfd597abcc2e,
                0x6c792ff54fc16c80b7730c18009fd5bacfd34b85cf38000f,
                0x7040c00359225599d7b7533c408b001080bcbc542f458404]))))
          (.node
            (.node
              (.leaf 9022 0x205e3856fd7a8575e)
              (.leaf 9023 (packHex 0 [
                0x140000,
                0x8eda32a838e311bcd006b086848f0e2d14c39c2020,
                0x710ef37fc719adeed6037f81ff00caa6181,
                0x819cf4a6bf08151255810003dc8808002ff629bcd0aa13ed,
                0xb82040007d29acf17511b02800850009c0a40736ec62794e])))
            (.node
              (.leaf 9024 (packHex 0 [
                0x24000000000016bdd8021400,
                0x588059571eaa7c6e89ed0b77c42040000000000000409242,
                0xcaf8557268e48fecb86806f403fd56387000000000000000,
                0x72734af913ceb23f614af026e00b1a830611d81f73f490a2,
                0xfe12ee00da001ee628500778d97d2187adc72620002b0102,
                0x800f6a57e988f49ed25500003b8614002cd24a69ac1978c1,
                0xd820a000cf3bd731781eba6680890048abee24fb6153ef46]))
              (.leaf 9025 0))))))

/-- Kernel-checked Algorithm 1 certificate for `8962 ≤ b ≤ 9025`. -/
theorem certChunk_140_ok : ∃ node : CertNode, verifyNode node 8962 9025 = true :=
  ⟨certChunk_140, by decide⟩

private def certChunk_141 : CertNode :=
  .node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 9026 (packHex 0 [
                0x100000000000003,
                0x39bd899e2f8f10231b771661a01bd00ff5d0e18a8bc528a6,
                0x42b47c6ad300368007b98a1401975e95c9d7d7b513300001,
                0xdc30a000eefe393050a38660c0890002a5e70a4e7adb4470]))
              (.leaf 9027 (packHex 0 [
                0x100000000000001137d52c9dadf,
                0x16e10a6b6ac0ff8065588c0c07e328f4ad9cdbbfde58001e,
                0xe8404002da18e1e19f7569c241040002a3d173d48d2672a2])))
            (.node
              (.leaf 9028 0x10002c98ba615247b992a)
              (.leaf 9029 (packHex 0 [
                0xc0,
                0x9a9c40c00b94b49d900007ba20a0006bb9ec5e31d26ed52]))))
          (.node
            (.node
              (.leaf 9030 (packHex 0 [
                0xa000000000004c0b5faaa7b8f8fb48,
                0x885ca822502d60241730e10000000000000000b3fcd87ad0,
                0xa89b8d0fa5c07a801ddf8a0c007375871a5448cb5868000c,
                0x5c406001c237bbf83a74ec58c1050002f58bd38c2ce34286]))
              (.leaf 9031 0x4e582c67614e91d4e))
            (.node
              (.leaf 9032 (packHex 0 [
                0x400000,
                0x9312c4d6cd45c35e0cdbe01f1301784132b0c7040,
                0x19a8e09a14f47c12140001721840004ad153e6d9980ca10]))
              (.leaf 9033 (packHex 0 [
                0x800000000001b454a21f08df,
                0x4824559e07038ca1186129e78381000a0d2f2f194210b096])))))
        (.node
          (.node
            (.node
              (.leaf 9034 0x10006e961ff0e88daef5a)
              (.leaf 9035 (packHex 0 [
                0xc00000000011e54,
                0xea37c818f0aa6253ef57be49074d0ae7bc10140000000000,
                0x4f13e9ffc764227f2c42886c16b00b5f38c1199ad6c991,
                0x52c06c513e8046800bdb8a0c0089a0ca89133ebeae600006,
                0x2c30600056833941c0f33a50010600108219e4711da1d9d8])))
            (.node
              (.leaf 9036 (packHex 0 [
                0x22de05,
                0x753309937a999b600e000205a2830002cd0c15fc4d00ba2e]))
              (.leaf 9037 0x10004447842f9e575dfce)))
          (.node
            (.node
              (.leaf 9038 0xc864e073db2e913ae)
              (.leaf 9039 (packHex 0 [
                0x12599f,
                0x80891c68fac08c00148003d78281000223e8acc91e042a24])))
            (.node
              (.leaf 9040 (packHex 0 [
                0x1a6e93,
                0x5de2280ec5aac1601860051b828100030a6bb0bb7358b7fa]))
              (.leaf 9041 0x6b3028ab183f0968c)))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 9042 (packHex 0 [
                0x400000000000000d193ee45abff115af2cd46077002d1,
                0x5860200076e99e4609a0641101020003096b33d6b1972288]))
              (.leaf 9043 0x41ffdadc02edd06b0))
            (.node
              (.leaf 9044 (packHex 0 [
                0x180000000000,
                0x23bf68a4cdd56f56d203d538c5406c3060bf31c28000000,
                0x575fcb911e38782cf2e3f3817e007cef182027419,
                0x4a16cd35fd462f00050a880c00402423a3a0060d11c00003,
                0x4030600240e1eb2c2de69f44410600078f3f5565458ce64c]))
              (.leaf 9045 (packHex 0 [
                0x600000,
                0x844180da69fe2e301475e90b142197015d49c7060,
                0x4cbbf7da7850ec60400018a1860002052cf0f91e4a59be]))))
          (.node
            (.node
              (.leaf 9046 0x2b22f386db9b5647e)
              (.leaf 9047 (packHex 0 [
                0x20,
                0x42e7a4802956d17df4000ade201001bc5c27e929b1669ce])))
            (.node
              (.leaf 9048 (packHex 0 [
                0x800000000002e677e7d3f850d8c4c6,
                0xb58aea64486b3097311900c00000000000000271f1714859,
                0x4e6bcbed1fc0960029b70c08005144f083b6f87778580005,
                0xc0304001f9cf29010aec8e92808400108d065eba3e57bfcc]))
              (.leaf 9049 (packHex 0 [
                0x1000000000000034680ebca49,
                0x18898dfef686879088c05a22c382000365eef109412b6236])))))
        (.node
          (.node
            (.node
              (.leaf 9050 (packHex 0 [
                0x400000,
                0x263fa7a48820bbc6b548d4e310a13740dfa5c7040,
                0xbf1358bf20b2ac51800013c184000383e14a6cc277af22]))
              (.leaf 9051 (packHex 0 [
                0x10000000000000002f496e,
                0xabe5ce2c9acf61f01e20074162810010592e5cd02e370372])))
            (.node
              (.leaf 9052 (packHex 0 [
                0x400000,
                0x351b7fee9314f1db60cda25af324e3b6859bd0c8040,
                0x47affb43fb4e3737f00003221840021dce67a321b78d6fc]))
              (.leaf 9053 0x100020b114a107febcc82)))
          (.node
            (.node
              (.leaf 9054 0x373cbff47ee29bd02)
              (.leaf 9055 0x24b965ec88c37d81e))
            (.node
              (.leaf 9056 (packHex 0 [
                0x2000000000000001723eee,
                0xd9cb0ccbbd53d330338011bfa3020002f56847aebed4e50a]))
              (.leaf 9057 0x227082f11126742c0a))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf 9058 (packHex 0 [
                0x20,
                0xdd7546b65741ac33e4000cca2010008fc1473b99081c712]))
              (.leaf 9059 0x1ca0288b6827146866))
            (.node
              (.leaf 9060 (packHex 0 [
                0x20,
                0x1d55cfabb655277b7c00087a20100025b53b14e3d44ff92]))
              (.leaf 9061 0x3000366837e3e7a952b08)))
          (.node
            (.node
              (.leaf 9062 (packHex 0 [
                0x60000000000009f4b6ce30ef9e7c0,
                0x49bb7a8e21026601b4d70e080864b4934d6d8f1c3df0001b,
                0x88402000e289d6d87c5533e040830003baa5ce52f984b8d8]))
              (.leaf 9063 (packHex 0 [
                0x1c0000000000513b296c5e31671bf8c28682dc7c0b9d0,
                0xee59c20300000000000013b327a0c720dc2171a2137582f2,
                0x183aa182af7acee96df0d627dca100bf002768142001e56,
                0x67de053c8aa7910002008810001e027ad43e91b330d80001,
                0xa0306000070dbfd09d41be4a00870002a2e3d768885342e2])))
            (.node
              (.leaf 9064 (packHex 0 [
                0x80000000000061768f43b136,
                0x2e5dd595b73487c08cc05e8c0381000b9292ac6d7b84a62c]))
              (.leaf 9065 (packHex 0 [
                0x100000000000000268e634,
                0xc4f704e7b7cd13f041201a280301000f4e6985b972c9da26])))))
        (.node
          (.node
            (.node
              (.leaf 9066 0xd9d89b6246d3fc5cc)
              (.leaf 9067 0x5a1410dfeafc8ac3a))
            (.node
              (.leaf 9068 0x100026fca686ea9f21770)
              (.leaf 9069 0x40baccd4e5b9fc9f2)))
          (.node
            (.node
              (.leaf 9070 0x2d01910476979912e)
              (.leaf 9071 (packHex 0 [
                0x100000000000000d7509dc,
                0xfb8137bc8dba26504ac020f8a30100153f79360c1f8ba406])))
            (.node
              (.leaf 9072 (packHex 0 [
                0x4a6482364bb08356d7d100268006e,
                0x5c502002beb358d52a2dc1f081020002c8986753bf0b45ac]))
              (.leaf 9073 (packHex 0 [
                0x800000000000d75bd991a688,
                0x64c225e45ff48d412a0149dd24010005f0edaa684bb9d472]))))))
      (.node
        (.node
          (.node
            (.node
              (.leaf 9074 0x100027774b4ac81ad6024)
              (.leaf 9075 (packHex 0 [
                0x400000000000003157cdf5c55ed05c290530e087c0380,
                0xa46020031e19db974e4b1e8f81020002dc1251728d9b386a])))
            (.node
              (.leaf 9076 0x1000cff90ac944878132a)
              (.leaf 9077 (packHex 0 [
                0x60,
                0x9dd13917b1f0119d14000d1e20500027700a642a8880e06]))))
          (.node
            (.node
              (.leaf 9078 (packHex 0 [
                0x400,
                0x20a8a587760dd10b397021820bd40617c86020,
                0x11bbf2377cad4954c0000d018200055884908846a9296e]))
              (.leaf 9079 (packHex 0 [
                0x800000000003475d77aff5d5,
                0xc2df183729e08e71510194d3e4010002cd9ec5ab6de6a672])))
            (.node
              (.leaf 9080 (packHex 0 [
                0x20,
                0x1537d798fea49e639400032218100020b213596d9135f20]))
              (.leaf 9081 (packHex 0 [
                0x60000000000000ee680236c060d6e,
                0xb6f2083219c1b680f9608e0800f2af72672615b22fd80012,
                0xf04020000b43490705b02cb740830007a10d77d996dce6fc])))))
        (.node
          (.node
            (.node
              (.leaf 9082 (packHex 0 [
                0x8000000000000509ff84733e,
                0x989fbaaafaca876084805580438100029930ea985ab3326a]))
              (.leaf 9083 (packHex 0 [
                0x10d027,
                0x6e6dcb41aeccf0a00dc001f8e2810005c76390a12a06caec])))
            (.node
              (.leaf 9084 (packHex 0 [
                0x20,
                0x118bafa75fd136291d0000f12201000356a8da1f6ac7b65e]))
              (.leaf 9085 (packHex 0 [
                0x60000000000029c0da0d746cdbd4d,
                0x6b35b2ca2b838803405c8e08106ea29f79d035f5fbb8002a,
                0x50402000bab053b23eb3d39bc10300087af0c640a12da776]))))
          (.node
            (.node
              (.leaf 9086 (packHex 0 [
                0xa00000000002d312b13cb4c3751b3e,
                0xa2668663e45d607824e9010000000000000007146154ddd0,
                0xff2f27be7340da804e2c0c0c02ce025131e7b62e4d680019,
                0x6c404001341ba9da7161480b4105000204028c21620baeb8]))
              (.leaf 9087 (packHex 0 [
                0x20,
                0x159364afca03fff20565a3d829a013b50181,
                0x811251943919be7dbb11000561080c03045332560ae92142,
                0x10204000370f856e3fb4640c00840003c397c77505d48968])))
            (.node
              (.leaf 9088 (packHex 0 [
                0x10000000000006c,
                0xd4b995e493bad49b2931be629c35782f7038e1a3fd8b82fc,
                0xf6824c9e77805900117c0a14069ecd59061bcabe33c80003,
                0x3830a00285e69f3159e81257c08800165f08cf19032be47c]))
              (.leaf 9089 (packHex 0 [
                0x2000000000000010db47ed,
                0x80308fbc5f7d8ef04fe024cd630200022cb4ac708bad5b1a])))))))

/-- Kernel-checked Algorithm 1 certificate for `9026 ≤ b ≤ 9089`. -/
theorem certChunk_141_ok : ∃ node : CertNode, verifyNode node 9026 9089 = true :=
  ⟨certChunk_141, by decide⟩

end Papers.arxiv_2406_06191
