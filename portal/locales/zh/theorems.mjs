export const theoremsZh = {
  "QuantumProgram.UnitaryProgram.toChannel_eq_iff_pauliGenerators": {
    "title": "泡利生成元与信道相等",
    "scope": "在同一个寄存器上，两个酉程序给出同一信道，当且仅当它们对全部单点 X、Z 生成元的共轭作用一致。"
  },
  "QuantumProgram.UnitaryProgram.toChannel_controlled_eq_iff": {
    "title": "相干控制下的相等性",
    "scope": "受控信道相等，当且仅当原程序算符相等。"
  },
  "TrotterError.isOrderOf_suzukiData": {
    "title": "任意正整数 k 对应的 2k 阶公式",
    "scope": "对完备实赋范代数中的有限族，当 h 趋于零时，局部误差为 O(h<sup>2k+1</sup>)。下方与论文的比较针对四阶公式。"
  },
  "Qudit.QuantumChannel.exists_cloning_iff": {
    "title": "一对态的精确克隆",
    "scope": "存在同时克隆两个密度算子的信道，当且仅当两者相等或支撑正交。"
  },
  "Qudit.QuantumChannel.no_cloning_with_ancilla": {
    "title": "公共空白态",
    "scope": "对两种输入都提供相同的辅助态，克隆的限制保持不变。"
  },
  "Qudit.QuantumChannel.exists_broadcasting_channel_iff": {
    "title": "普适广播",
    "scope": "存在广播所有密度算子的单一信道，当且仅当有限维输入空间的维数至多为 1。该命题对所有输入量化。"
  },
  "Qudit.Density.one_sub_fidelity_le_traceDistance": {
    "title": "下界",
    "scope": "对同一有限维系统的任意两个态，1 减去根保真度不超过迹距离。"
  },
  "Qudit.Density.traceDistance_le_sqrt_one_sub_fidelity_sq": {
    "title": "上界",
    "scope": "迹距离不超过 1 减去保真度平方后所得值的平方根。"
  },
  "Qudit.Density.traceDistance_pure_pure": {
    "title": "纯态情形",
    "scope": "两个单位向量内积的模精确决定相应纯态的迹距离。"
  },
  "Qudit.POVM.abs_sum_probability_sub_le_traceDistance": {
    "title": "测量事件",
    "scope": "对有限 POVM 的任意结果子集，概率差的绝对值不超过迹距离。"
  },
  "Qudit.Ensemble.measuredMutualInfo_eq_holevoChi": {
    "title": "将测量视为信道",
    "scope": "在标准正交基中记录有限个结果，经典互信息就等于所得系综的 Holevo 信息。"
  },
  "Qudit.Ensemble.measuredMutualInfo_le_holevoChi": {
    "title": "Holevo 界",
    "scope": "对任意有限系综和有限 POVM，测量互信息不超过输入的 Holevo 信息。"
  },
  "Qudit.QuantumChannel.relativeEntropy_map_le": {
    "title": "Umegaki 相对熵",
    "scope": "所有有限维量子信道都满足该不等式，包括输入相对熵为无穷大的情形。"
  },
  "Qudit.QuantumChannel.sandwichedRenyiRelativeEntropy_map_le": {
    "title": "夹心 Rényi 相对熵",
    "scope": "对每个严格大于 1 的实数阶 α，库中也证明了数据处理不等式。"
  },
  "Qudit.Density.vonNeumannEntropy_strongSubadditivity": {
    "title": "强次可加性",
    "scope": "任意三分系统的密度算子都满足这条四项熵不等式。"
  },
  "Qudit.Density.conditionalEntropy_le_partialTraceRight": {
    "title": "扩大条件系统",
    "scope": "条件熵 S(A | BC) 不超过 S(A | B)。"
  },
  "Qudit.Density.conditionalMutualInfo_nonneg": {
    "title": "条件互信息非负",
    "scope": "即使约化态有零本征值，I(A : C | B) 仍然非负。"
  },
  "Qudit.Superoperator.isCompletelyPositive_iff_choi_positive": {
    "title": "Choi 算子的正性",
    "scope": "算符间的线性映射完全正，当且仅当其未归一化的 Choi 算子为正。"
  },
  "Qudit.Superoperator.isCompletelyPositive_iff_exists_kraus": {
    "title": "有限 Kraus 表示",
    "scope": "完全正性等价于存在有限 Kraus 族。"
  },
  "Qudit.QuantumChannel.exists_dilation_map": {
    "title": "Stinespring 扩张",
    "scope": "每个信道都有一个到输出与环境联合空间的等距映射。对环境取偏迹后，在任意密度算子上都能恢复该信道的作用。"
  },
  "QuantumProgram.FourierIteration.qftCirOp_apply_eq": {
    "title": "电路对任意向量的作用",
    "scope": "对任意寄存器向量，门序列的算符作用等于归一化离散傅里叶变换。"
  },
  "QuantumProgram.FourierIteration.validTot_circuit_qftOp": {
    "title": "计数循环程序的完全正确性",
    "scope": "对非空寄存器和任意单位输入向量，无论初始经典存储为何，程序都将终止并输出傅里叶变换结果。"
  },
  "QuantumProgram.PhaseEstimation.estimate_energy_success": {
    "title": "单次能量估计",
    "scope": "对满足窗口条件的本征向量，按指定计划执行时，得到可接受读数的概率至少为 1 − P。"
  },
  "QuantumProgram.PhaseEstimation.spectral_energy_success": {
    "title": "谱平均",
    "scope": "若一组本征基的每个标签均满足窗口条件，则对任意输入密度算子，各基向量成功概率按玻恩权重取平均后至少为 1 − P。目标能量取决于抽中的标签。"
  },
  "QuantumProgram.IsingChain.selectedCircuit_spec": {
    "title": "同时保证精度与门数",
    "scope": "生成的门序列满足算符范数容限，其 CNOT 门数等于外场优先和相互作用优先两个方案中的较小值。"
  },
  "QuantumProgram.IsingChain.selectedCircuit_probability_error_le": {
    "title": "读出保证",
    "scope": "对任意输入密度算子和任意有限 POVM，每个结果的概率绝对误差都不超过 ε。"
  },
  "QuantumProgram.PauliString.Sampling.failure_le": {
    "title": "有限采样预算",
    "scope": "给定容限 ε > 0 和失败预算 δ > 0，将 ∑ᵢ cᵢ²/(δε²) 向上取整作为每项的采样次数，且每项至少采样一次。绝对误差达到或超过 ε 的概率至多为 δ。"
  },
  "QuantumProgram.VQE.median_failure_le": {
    "title": "固定的 VQE 制备",
    "scope": "固定电路与输入，取 ε > 0、0 &lt; δ ≤ 1。按指定方法取独立分块均值的中位数，也能将失败概率限制在 δ 以内。这只保证一种固定制备下的测量精度，不保证自适应参数搜索收敛。"
  }
}
