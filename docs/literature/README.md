# 文献索引

九篇论文各有一个 Lean 模块。表中说明实际进入代码的模型或命题。导入单篇可以直接读相应声明，也可以用 `import Overprecision.Literature` 加载全组。[书目](references.bib)

| 类别 | 论文与 Lean 源码 | 核验范围与阅读笔记 |
| --- | --- | --- |
| 概念与概率机制 | [Moore & Healy (2008)](../../Overprecision/Literature/Foundations/MooreHealy2008.lean) | 三类表现、作者勘误后的权重、联合高斯模型与任务条件平均误差。[分步推导](notes/foundations_sources.md) |
| 信息精度与资产价格 | [Daniel, Hirshleifer & Subrahmanyam (1998)](../../Overprecision/Literature/Theory/DanielHirshleiferSubrahmanyam1998.lean) | 附录 C 的四状态期望与 C17 收益协方差的符号。[原式与证明](notes/theory_sources.md) |
| 私人信号与投资需求 | [Odean (1998)](../../Overprecision/Literature/Theory/Odean1998.lean) | C2/C3 条件矩参数式、C6 需求、固定价格比较及二次目标最优性。[原式与证明](notes/theory_sources.md) |
| 区间测量 | [Soll & Klayman (2004)](../../Overprecision/Literature/Measurement/SollKlayman2004.lean) | 作者预印本 A1–A5 的测量模型、联合独立性下的协方差关系，以及覆盖率。[版本与证明](notes/measurement_sources.md) |
| 区间测量 | [Ben-David, Graham & Harvey (2013)](../../Overprecision/Literature/Measurement/BenDavidGrahamHarvey2013.lean) | 分位区间推算隐含波动率、尺度变化、横截面标准化及年化。[版本与证明](notes/measurement_sources.md) |
| 区间报告方式 | [Haran, Moore & Morewedge (2010)](../../Overprecision/Literature/Measurement/HaranMooreMorewedge2010.lean) | SPIES 分箱概率和末箱按比例计算的代数，以及扩区间时的覆盖率定理与反例。[干预与证明](notes/interventions.md) |
| 激励与行为测量 | [Mannes & Moore (2013)](../../Overprecision/Literature/Measurement/MannesMoore2013.lean) | 原文表 1 的奖励规则、期望奖励和行为指标的数学性质。[干预与证明](notes/interventions.md) |
| 反馈信息与相对判断 | [Moore & Small (2007)](../../Overprecision/Literature/Learning/MooreSmall2007.lean) | 实验启发下，在联合高斯模型中比较观察准确本人分数与观察带噪信号。[干预与证明](notes/interventions.md) |
| 区间更新 | [Merkle & Schreiber (2025)](../../Overprecision/Literature/Learning/MerkleSchreiber2025.lean) | §3 与式 (4) 启发的一期可测事件更新、真实期望漂移和零漂移条件。[分步推导](notes/learning_sources.md) |

## 如何读声明的来源

- **原文的选定数学内容。** 公式和页码见各文件头及阅读笔记。例如 DHS 附录 C17 的收益协方差，以及 Mannes–Moore 表 1 的奖励规则。
- **作者勘误。** Moore–Healy p.505 的回归系数采用作者公布的更正。联合分布、条件期望和任务条件误差的形式化细节在同一文件内单独标注。[作者研究页](https://healy.econ.ohio-state.edu/research.php)
- **推论与解释性建模。** 固定正态基准中的条件误差比较、区间覆盖反例、固定步长的漂移，按各文件列出的数学假设理解。实验样本结果和识别边界由阅读笔记记录。

另外两个模块属于本项目的研究扩展。[`CrossBiasInterventions`](../../Overprecision/Literature/Learning/CrossBiasInterventions.lean) 比较同一仿射干预如何改变自身均值、相对均值及方差。[`FeedbackDesign`](../../Overprecision/FeedbackDesign.lean) 在同一个生成过程下比较两种披露内容对均方误差与任务条件偏差的影响。[任务基准推导](../feedback-design/README.md)
