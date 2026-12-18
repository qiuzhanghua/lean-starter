module

public import Mathlib
public import Cslib

/-!
# PreCheck —— 验证 mathlib4 与 cslib 两个库都可用

同时 `import Mathlib` 和 `import Cslib`，只要本文件编译通过，
就说明两边的 olean 都能被找到、被正确解析。

Mathlib 是按模块系统（module system）设计的，所以本文件用 `module` 开头。
-/

-- 来自 Mathlib：自然数加法交换律
example (a b : Nat) : a + b = b + a := Nat.add_comm a b

-- 来自 Mathlib：`Finset.sum` 存在
#check @Finset.sum

-- 来自 Cslib（命名空间是 Cslib.Automata）：确定自动机的转移函数
#check @Cslib.Automata.DA.run
#check @Cslib.Automata.DA.run'
