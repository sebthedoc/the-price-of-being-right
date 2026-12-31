import Assembly
import KAll
import ClassZ

/-! Small pairs (EXISTENCE, Appendix AA): cases I, II, IIIa and the naming; case IIIb as a hypothesis. -/
set_option autoImplicit false

open Finset

namespace VNM.SmallPairs

open VNM.NearEqualAll VNM.LargeNear VNM.Types81112

abbrev N6 := Fin 6 → Fin 6

def data0 : List (ℕ × N6 × N6) :=
  [(20, ![1,5,2,0,3,4], ![4,5,2,0,3,1]),
   (24, ![1,4,2,0,3,5], ![5,4,2,0,3,1]),
   (28, ![2,4,1,0,5,3], ![3,4,1,0,5,2]),
   (34, ![1,5,2,0,4,3], ![3,5,2,0,4,1]),
   (40, ![1,3,2,0,4,5], ![5,3,2,0,4,1]),
   (42, ![2,3,1,0,5,4], ![4,3,1,0,5,2]),
   (54, ![1,0,3,2,4,5], ![2,0,3,1,4,5]),
   (56, ![1,4,2,0,3,5], ![5,4,2,0,3,1]),
   (58, ![1,4,2,0,3,5], ![2,5,1,0,3,4]),
   (60, ![1,3,2,0,4,5], ![2,5,1,0,4,3]),
   (62, ![3,0,1,4,2,5], ![4,0,1,3,2,5]),
   (66, ![1,4,2,0,5,3], ![3,4,2,0,5,1]),
   (68, ![1,3,2,0,5,4], ![4,3,2,0,5,1]),
   (70, ![2,3,1,0,4,5], ![5,3,1,0,4,2]),
   (84, ![1,5,2,0,3,4], ![4,5,2,0,3,1]),
   (86, ![1,5,2,0,3,4], ![2,4,1,0,3,5]),
   (90, ![1,0,3,2,5,4], ![2,0,3,1,5,4]),
   (92, ![1,3,2,0,5,4], ![2,4,1,0,5,3]),
   (94, ![3,0,1,4,2,5], ![5,0,1,3,2,4]),
   (98, ![1,5,2,0,4,3], ![3,5,2,0,4,1]),
   (102, ![1,5,2,0,4,3], ![2,3,1,0,4,5]),
   (106, ![1,4,2,0,5,3], ![2,3,1,0,5,4]),
   (108, ![1,0,4,2,5,3], ![2,0,4,1,5,3]),
   (110, ![4,0,1,3,2,5], ![5,0,1,3,2,4]),
   (118, ![3,0,1,4,2,5], ![4,0,1,3,2,5]),
   (122, ![3,0,1,4,2,5], ![5,0,1,3,2,4]),
   (124, ![4,0,1,3,2,5], ![5,0,1,3,2,4]),
   (126, ![3,0,1,4,2,5], ![4,0,1,3,2,5]),
   (129, ![1,5,3,0,4,2], ![2,5,3,0,4,1]),
   (136, ![1,2,3,0,4,5], ![5,2,3,0,4,1]),
   (137, ![3,2,1,0,5,4], ![4,2,1,0,5,3]),
   (149, ![1,0,2,3,4,5], ![3,0,2,1,4,5]),
   (152, ![1,4,2,0,3,5], ![5,4,2,0,3,1]),
   (153, ![1,4,2,0,3,5], ![2,0,1,4,3,5]),
   (156, ![1,2,3,0,4,5], ![3,5,1,0,4,2]),
   (157, ![2,0,1,4,3,5], ![4,0,1,2,3,5]),
   (163, ![1,0,2,4,3,5], ![4,0,2,1,3,5]),
   (168, ![1,3,2,0,4,5], ![5,3,2,0,4,1]),
   (169, ![1,3,2,0,4,5], ![2,0,1,3,4,5]),
   (170, ![1,2,3,0,4,5], ![3,0,1,2,4,5]),
   (171, ![2,0,1,3,4,5], ![3,0,1,2,4,5])]

def data1 : List (ℕ × N6 × N6) :=
  [(184, ![1,4,2,0,3,5], ![5,4,2,0,3,1]),
   (185, ![0,3,2,1,4,5], ![1,3,2,0,4,5]),
   (186, ![0,2,3,1,4,5], ![1,2,3,0,4,5]),
   (187, ![0,4,2,1,3,5], ![1,4,2,0,3,5]),
   (188, ![0,3,2,1,4,5], ![1,3,2,0,4,5]),
   (189, ![0,3,2,1,4,5], ![1,3,2,0,4,5]),
   (190, ![0,2,3,1,4,5], ![1,2,3,0,4,5]),
   (192, ![2,1,3,0,4,5], ![5,1,3,0,4,2]),
   (193, ![3,1,2,0,5,4], ![4,1,2,0,5,3]),
   (194, ![2,1,3,0,4,5], ![5,1,3,0,4,2]),
   (195, ![1,0,2,4,3,5], ![2,4,1,0,3,5]),
   (196, ![2,3,1,0,4,5], ![5,3,1,0,4,2]),
   (197, ![1,0,2,3,4,5], ![2,3,1,0,4,5]),
   (198, ![2,3,1,0,4,5], ![5,3,1,0,4,2]),
   (199, ![0,3,1,2,4,5], ![2,3,1,0,4,5]),
   (200, ![3,2,1,0,5,4], ![4,2,1,0,5,3]),
   (201, ![3,2,1,0,5,4], ![4,2,1,0,5,3]),
   (202, ![1,0,3,2,5,4], ![3,2,1,0,5,4]),
   (203, ![0,2,1,3,5,4], ![3,2,1,0,5,4]),
   (204, ![1,0,4,2,5,3], ![4,2,1,0,5,3]),
   (205, ![0,2,1,3,5,4], ![4,2,1,0,5,3]),
   (206, ![0,3,1,2,4,5], ![5,3,1,0,4,2]),
   (212, ![2,1,3,0,4,5], ![3,0,2,1,4,5]),
   (213, ![1,0,2,3,4,5], ![3,0,2,1,4,5]),
   (214, ![0,1,3,2,4,5], ![2,1,3,0,4,5]),
   (215, ![0,4,1,2,3,5], ![2,4,1,0,3,5]),
   (216, ![2,0,3,1,5,4], ![3,1,2,0,5,4]),
   (217, ![0,1,2,3,5,4], ![3,1,2,0,5,4]),
   (218, ![1,0,3,2,5,4], ![2,0,3,1,5,4]),
   (219, ![0,5,1,3,2,4], ![3,5,1,0,2,4]),
   (221, ![0,5,1,3,2,4], ![1,4,0,3,2,5]),
   (222, ![0,4,1,2,3,5], ![1,5,0,2,3,4]),
   (226, ![2,1,3,0,4,5], ![3,5,2,0,4,1]),
   (227, ![1,0,2,4,3,5], ![4,0,2,1,3,5]),
   (230, ![0,3,1,2,4,5], ![2,3,1,0,4,5]),
   (231, ![0,3,1,2,4,5], ![2,3,1,0,4,5]),
   (232, ![2,0,4,1,5,3], ![4,1,2,0,5,3]),
   (233, ![0,1,2,3,5,4], ![4,1,2,0,5,3]),
   (235, ![0,5,1,3,2,4], ![1,3,0,4,2,5]),
   (236, ![1,0,4,2,5,3], ![2,0,4,1,5,3]),
   (237, ![0,5,1,3,2,4], ![4,5,1,0,2,3])]

def data2 : List (ℕ × N6 × N6) :=
  [(238, ![0,3,1,2,4,5], ![1,5,0,2,4,3]),
   (246, ![0,1,3,2,4,5], ![2,1,3,0,4,5]),
   (248, ![0,3,2,1,4,5], ![5,3,2,0,4,1]),
   (250, ![0,4,2,1,3,5], ![2,5,0,1,3,4]),
   (252, ![0,3,2,1,4,5], ![2,5,0,1,4,3]),
   (254, ![3,1,0,4,2,5], ![4,1,0,3,2,5]),
   (257, ![1,4,3,0,5,2], ![2,4,3,0,5,1]),
   (260, ![1,2,3,0,5,4], ![4,2,3,0,5,1]),
   (261, ![3,2,1,0,4,5], ![5,2,1,0,4,3]),
   (276, ![1,5,2,0,3,4], ![4,5,2,0,3,1]),
   (277, ![1,5,2,0,3,4], ![2,0,1,4,3,5]),
   (281, ![1,0,2,3,5,4], ![3,0,2,1,5,4]),
   (284, ![1,2,3,0,5,4], ![3,4,1,0,5,2]),
   (285, ![2,0,1,4,3,5], ![5,0,1,2,3,4]),
   (288, ![2,1,3,0,5,4], ![4,1,3,0,5,2]),
   (289, ![3,1,2,0,4,5], ![5,1,2,0,4,3]),
   (290, ![2,1,3,0,5,4], ![4,1,3,0,5,2]),
   (291, ![1,0,2,4,3,5], ![2,5,1,0,3,4]),
   (292, ![3,2,1,0,4,5], ![5,2,1,0,4,3]),
   (293, ![3,2,1,0,4,5], ![5,2,1,0,4,3]),
   (294, ![1,0,3,2,4,5], ![3,2,1,0,4,5]),
   (295, ![0,2,1,3,4,5], ![3,2,1,0,4,5]),
   (296, ![2,3,1,0,5,4], ![4,3,1,0,5,2]),
   (297, ![1,0,2,3,5,4], ![2,3,1,0,5,4]),
   (298, ![2,3,1,0,5,4], ![4,3,1,0,5,2]),
   (299, ![0,3,1,2,5,4], ![2,3,1,0,5,4]),
   (300, ![1,0,4,2,5,3], ![4,3,1,0,5,2]),
   (301, ![0,2,1,3,4,5], ![5,2,1,0,4,3]),
   (302, ![0,3,1,2,5,4], ![4,3,1,0,5,2]),
   (308, ![2,0,3,1,4,5], ![3,1,2,0,4,5]),
   (309, ![0,1,2,3,4,5], ![3,1,2,0,4,5]),
   (310, ![1,0,3,2,4,5], ![2,0,3,1,4,5]),
   (311, ![0,4,1,3,2,5], ![3,4,1,0,2,5]),
   (312, ![2,1,3,0,5,4], ![3,0,2,1,5,4]),
   (313, ![1,0,2,3,5,4], ![3,0,2,1,5,4]),
   (314, ![0,1,3,2,5,4], ![2,1,3,0,5,4]),
   (315, ![0,5,1,2,3,4], ![2,5,1,0,3,4]),
   (317, ![0,4,1,3,2,5], ![1,5,0,3,2,4]),
   (318, ![0,5,1,2,3,4], ![1,4,0,2,3,5]),
   (323, ![1,0,2,4,3,5], ![5,0,2,1,3,4]),
   (324, ![1,3,2,0,5,4], ![4,3,2,0,5,1])]

def data3 : List (ℕ × N6 × N6) :=
  [(325, ![1,3,2,0,5,4], ![2,0,1,3,5,4]),
   (326, ![1,2,3,0,5,4], ![3,0,1,2,5,4]),
   (327, ![2,0,1,3,5,4], ![3,0,1,2,5,4]),
   (340, ![1,5,2,0,3,4], ![4,5,2,0,3,1]),
   (341, ![0,3,2,1,5,4], ![1,3,2,0,5,4]),
   (342, ![0,2,3,1,5,4], ![1,2,3,0,5,4]),
   (343, ![0,5,2,1,3,4], ![1,5,2,0,3,4]),
   (348, ![0,3,2,1,5,4], ![1,3,2,0,5,4]),
   (349, ![0,3,2,1,5,4], ![1,3,2,0,5,4]),
   (350, ![0,2,3,1,5,4], ![1,2,3,0,5,4]),
   (354, ![2,1,3,0,5,4], ![3,4,2,0,5,1]),
   (355, ![1,0,2,4,3,5], ![5,0,2,1,3,4]),
   (356, ![2,0,4,1,5,3], ![4,3,2,0,5,1]),
   (357, ![0,1,2,3,4,5], ![5,1,2,0,4,3]),
   (359, ![0,4,1,3,2,5], ![1,3,0,4,2,5]),
   (362, ![0,3,1,2,5,4], ![2,3,1,0,5,4]),
   (363, ![0,3,1,2,5,4], ![2,3,1,0,5,4]),
   (364, ![1,0,4,2,5,3], ![2,0,4,1,5,3]),
   (365, ![0,4,1,3,2,5], ![5,4,1,0,2,3]),
   (366, ![0,3,1,2,5,4], ![1,4,0,2,5,3]),
   (372, ![0,3,2,1,5,4], ![4,3,2,0,5,1]),
   (374, ![0,5,2,1,3,4], ![2,4,0,1,3,5]),
   (378, ![0,1,3,2,5,4], ![2,1,3,0,5,4]),
   (380, ![0,3,2,1,5,4], ![2,4,0,1,5,3]),
   (382, ![3,1,0,4,2,5], ![5,1,0,3,2,4]),
   (385, ![1,5,3,0,4,2], ![2,5,3,0,4,1]),
   (389, ![1,5,3,0,4,2], ![3,2,1,0,4,5]),
   (393, ![1,4,3,0,5,2], ![3,2,1,0,5,4]),
   (396, ![1,0,4,2,5,3], ![3,0,4,1,5,2]),
   (397, ![4,0,1,2,3,5], ![5,0,1,2,3,4]),
   (405, ![2,0,1,4,3,5], ![4,0,1,2,3,5]),
   (409, ![2,0,1,4,3,5], ![5,0,1,2,3,4]),
   (412, ![4,0,1,2,3,5], ![5,0,1,2,3,4]),
   (413, ![2,0,1,4,3,5], ![4,0,1,2,3,5]),
   (417, ![2,5,3,0,4,1], ![3,1,2,0,4,5]),
   (419, ![1,0,2,4,3,5], ![4,0,2,1,3,5]),
   (421, ![0,2,1,3,4,5], ![3,2,1,0,4,5]),
   (423, ![0,2,1,3,4,5], ![3,2,1,0,4,5]),
   (424, ![3,0,4,1,5,2], ![4,1,3,0,5,2]),
   (426, ![0,1,3,2,5,4], ![4,1,3,0,5,2]),
   (427, ![0,5,1,2,3,4], ![1,2,0,4,3,5])]

def data4 : List (ℕ × N6 × N6) :=
  [(428, ![1,0,4,2,5,3], ![3,0,4,1,5,2]),
   (429, ![0,2,1,3,4,5], ![1,5,0,2,4,3]),
   (430, ![0,5,1,2,3,4], ![4,5,1,0,3,2]),
   (437, ![0,1,2,3,4,5], ![3,1,2,0,4,5]),
   (440, ![0,2,3,1,4,5], ![5,2,3,0,4,1]),
   (441, ![0,4,2,1,3,5], ![2,1,0,4,3,5]),
   (444, ![0,2,3,1,4,5], ![3,5,0,1,4,2]),
   (445, ![2,1,0,4,3,5], ![4,1,0,2,3,5]),
   (449, ![2,4,3,0,5,1], ![3,1,2,0,5,4]),
   (451, ![1,0,2,4,3,5], ![5,0,2,1,3,4]),
   (452, ![3,0,4,1,5,2], ![4,2,3,0,5,1]),
   (454, ![0,1,3,2,4,5], ![5,1,3,0,4,2]),
   (455, ![0,4,1,2,3,5], ![1,2,0,4,3,5]),
   (457, ![0,2,1,3,5,4], ![3,2,1,0,5,4]),
   (459, ![0,2,1,3,5,4], ![3,2,1,0,5,4]),
   (460, ![1,0,4,2,5,3], ![3,0,4,1,5,2]),
   (461, ![0,2,1,3,5,4], ![1,4,0,2,5,3]),
   (462, ![0,4,1,2,3,5], ![5,4,1,0,3,2]),
   (468, ![0,2,3,1,5,4], ![4,2,3,0,5,1]),
   (469, ![0,5,2,1,3,4], ![2,1,0,4,3,5]),
   (473, ![0,1,2,3,5,4], ![3,1,2,0,5,4]),
   (476, ![0,2,3,1,5,4], ![3,4,0,1,5,2]),
   (477, ![2,1,0,4,3,5], ![5,1,0,2,3,4]),
   (480, ![2,0,4,1,5,3], ![3,0,4,1,5,2]),
   (481, ![4,0,2,1,3,5], ![5,0,2,1,3,4]),
   (482, ![4,0,2,1,3,5], ![5,0,2,1,3,4]),
   (483, ![1,0,2,4,3,5], ![4,0,2,1,3,5]),
   (484, ![2,0,4,1,5,3], ![3,0,4,1,5,2]),
   (485, ![0,1,2,3,4,5], ![2,5,0,1,4,3]),
   (486, ![0,1,3,2,4,5], ![3,5,0,1,4,2]),
   (487, ![1,2,0,4,3,5], ![4,2,0,1,3,5]),
   (488, ![2,0,4,1,5,3], ![3,0,4,1,5,2]),
   (489, ![0,1,2,3,5,4], ![2,4,0,1,5,3]),
   (490, ![0,1,3,2,5,4], ![3,4,0,1,5,2]),
   (491, ![1,2,0,4,3,5], ![5,2,0,1,3,4]),
   (492, ![1,0,4,2,5,3], ![2,0,4,1,5,3]),
   (493, ![1,4,0,2,5,3], ![2,4,0,1,5,3]),
   (494, ![1,4,0,2,5,3], ![3,4,0,1,5,2]),
   (500, ![0,5,2,1,3,4], ![4,5,2,0,3,1]),
   (504, ![0,4,2,1,3,5], ![5,4,2,0,3,1]),
   (508, ![2,4,0,1,5,3], ![3,4,0,1,5,2])]

def data5 : List (ℕ × N6 × N6) :=
  [(513, ![1,3,4,0,5,2], ![2,3,4,0,5,1]),
   (514, ![1,2,4,0,5,3], ![3,2,4,0,5,1]),
   (515, ![4,2,1,0,3,5], ![5,2,1,0,3,4]),
   (528, ![2,1,4,0,5,3], ![3,1,4,0,5,2]),
   (529, ![4,1,2,0,3,5], ![5,1,2,0,3,4]),
   (530, ![4,2,1,0,3,5], ![5,2,1,0,3,4]),
   (531, ![4,2,1,0,3,5], ![5,2,1,0,3,4]),
   (532, ![2,1,4,0,5,3], ![3,1,4,0,5,2]),
   (533, ![1,0,2,3,4,5], ![2,5,1,0,4,3]),
   (534, ![1,0,3,2,4,5], ![3,5,1,0,4,2]),
   (535, ![0,2,1,4,3,5], ![4,2,1,0,3,5]),
   (536, ![2,4,1,0,5,3], ![3,4,1,0,5,2]),
   (537, ![1,0,2,3,5,4], ![2,4,1,0,5,3]),
   (538, ![1,0,3,2,5,4], ![3,4,1,0,5,2]),
   (539, ![0,2,1,4,3,5], ![5,2,1,0,3,4]),
   (540, ![2,4,1,0,5,3], ![3,4,1,0,5,2]),
   (541, ![0,4,1,2,5,3], ![2,4,1,0,5,3]),
   (542, ![0,4,1,2,5,3], ![3,4,1,0,5,2]),
   (546, ![1,5,2,0,4,3], ![3,5,2,0,4,1]),
   (547, ![1,5,2,0,4,3], ![2,0,1,3,4,5]),
   (553, ![1,0,2,3,5,4], ![4,0,2,1,5,3]),
   (554, ![1,2,4,0,5,3], ![4,3,1,0,5,2]),
   (555, ![2,0,1,3,4,5], ![5,0,1,2,4,3]),
   (562, ![2,0,3,1,4,5], ![3,5,2,0,4,1]),
   (563, ![0,1,2,4,3,5], ![4,1,2,0,3,5]),
   (566, ![1,0,3,2,4,5], ![2,0,3,1,4,5]),
   (567, ![0,3,1,4,2,5], ![4,3,1,0,2,5]),
   (568, ![2,1,4,0,5,3], ![4,0,2,1,5,3]),
   (569, ![1,0,2,3,5,4], ![4,0,2,1,5,3]),
   (571, ![0,3,1,4,2,5], ![1,5,0,3,2,4]),
   (572, ![0,1,4,2,5,3], ![2,1,4,0,5,3]),
   (573, ![0,5,1,2,4,3], ![2,5,1,0,4,3]),
   (574, ![0,5,1,2,4,3], ![1,3,0,2,4,5]),
   (578, ![1,4,2,0,5,3], ![3,4,2,0,5,1]),
   (579, ![1,4,2,0,5,3], ![2,0,1,3,5,4]),
   (581, ![1,0,2,3,4,5], ![5,0,2,1,4,3]),
   (582, ![1,2,4,0,5,3], ![4,0,1,2,5,3]),
   (583, ![2,0,1,3,5,4], ![4,0,1,2,5,3]),
   (594, ![2,0,3,1,5,4], ![3,4,2,0,5,1]),
   (595, ![0,1,2,4,3,5], ![5,1,2,0,3,4]),
   (596, ![2,1,4,0,5,3], ![4,3,2,0,5,1])]

def data6 : List (ℕ × N6 × N6) :=
  [(597, ![1,0,2,3,4,5], ![5,0,2,1,4,3]),
   (599, ![0,3,1,4,2,5], ![1,4,0,3,2,5]),
   (602, ![1,0,3,2,5,4], ![2,0,3,1,5,4]),
   (603, ![0,3,1,4,2,5], ![5,3,1,0,2,4]),
   (604, ![0,4,1,2,5,3], ![2,4,1,0,5,3]),
   (605, ![0,4,1,2,5,3], ![2,4,1,0,5,3]),
   (606, ![0,4,1,2,5,3], ![1,3,0,2,5,4]),
   (610, ![1,5,2,0,4,3], ![3,5,2,0,4,1]),
   (611, ![0,4,2,1,5,3], ![1,4,2,0,5,3]),
   (614, ![0,2,4,1,5,3], ![1,2,4,0,5,3]),
   (615, ![0,5,2,1,4,3], ![1,5,2,0,4,3]),
   (618, ![0,4,2,1,5,3], ![1,4,2,0,5,3]),
   (619, ![0,4,2,1,5,3], ![1,4,2,0,5,3]),
   (622, ![0,2,4,1,5,3], ![1,2,4,0,5,3]),
   (626, ![0,4,2,1,5,3], ![3,4,2,0,5,1]),
   (630, ![0,5,2,1,4,3], ![2,3,0,1,4,5]),
   (634, ![0,4,2,1,5,3], ![2,3,0,1,5,4]),
   (636, ![0,1,4,2,5,3], ![2,1,4,0,5,3]),
   (638, ![4,1,0,3,2,5], ![5,1,0,3,2,4]),
   (641, ![1,5,3,0,4,2], ![2,5,3,0,4,1]),
   (643, ![1,5,3,0,4,2], ![3,0,1,2,4,5]),
   (649, ![1,3,4,0,5,2], ![4,2,1,0,5,3]),
   (650, ![1,0,3,2,5,4], ![4,0,3,1,5,2]),
   (651, ![3,0,1,2,4,5], ![5,0,1,2,4,3]),
   (657, ![2,5,3,0,4,1], ![3,0,2,1,4,5]),
   (659, ![0,2,1,4,3,5], ![4,2,1,0,3,5]),
   (661, ![1,0,2,3,4,5], ![3,0,2,1,4,5]),
   (663, ![0,2,1,4,3,5], ![4,2,1,0,3,5]),
   (664, ![3,1,4,0,5,2], ![4,0,3,1,5,2]),
   (666, ![1,0,3,2,5,4], ![4,0,3,1,5,2]),
   (667, ![0,2,1,4,3,5], ![1,5,0,2,3,4]),
   (668, ![0,1,4,2,5,3], ![3,1,4,0,5,2]),
   (669, ![0,5,1,2,4,3], ![1,2,0,3,4,5]),
   (670, ![0,5,1,2,4,3], ![3,5,1,0,4,2]),
   (675, ![2,0,1,3,4,5], ![3,0,1,2,4,5]),
   (681, ![2,0,1,3,4,5], ![5,0,1,2,4,3]),
   (682, ![3,0,1,2,4,5], ![5,0,1,2,4,3]),
   (683, ![2,0,1,3,4,5], ![3,0,1,2,4,5]),
   (691, ![0,1,2,4,3,5], ![4,1,2,0,3,5]),
   (696, ![0,3,2,1,4,5], ![5,3,2,0,4,1]),
   (697, ![0,3,2,1,4,5], ![2,1,0,3,4,5])]

def data7 : List (ℕ × N6 × N6) :=
  [(698, ![0,2,3,1,4,5], ![3,1,0,2,4,5]),
   (699, ![2,1,0,3,4,5], ![3,1,0,2,4,5]),
   (705, ![2,3,4,0,5,1], ![4,1,2,0,5,3]),
   (706, ![3,2,4,0,5,1], ![4,0,3,1,5,2]),
   (709, ![1,0,2,3,4,5], ![5,0,2,1,4,3]),
   (710, ![0,3,1,2,4,5], ![5,3,1,0,4,2]),
   (711, ![0,3,1,2,4,5], ![1,2,0,3,4,5]),
   (713, ![0,2,1,3,5,4], ![4,2,1,0,5,3]),
   (714, ![1,0,3,2,5,4], ![4,0,3,1,5,2]),
   (715, ![0,2,1,3,5,4], ![1,3,0,2,5,4]),
   (717, ![0,2,1,3,5,4], ![4,2,1,0,5,3]),
   (718, ![0,3,1,2,4,5], ![5,3,1,0,4,2]),
   (720, ![2,0,3,1,5,4], ![4,0,3,1,5,2]),
   (721, ![3,0,2,1,4,5], ![5,0,2,1,4,3]),
   (722, ![2,0,3,1,5,4], ![4,0,3,1,5,2]),
   (723, ![0,1,2,4,3,5], ![2,5,0,1,3,4]),
   (724, ![3,0,2,1,4,5], ![5,0,2,1,4,3]),
   (725, ![1,0,2,3,4,5], ![3,0,2,1,4,5]),
   (726, ![0,1,3,2,4,5], ![3,2,0,1,4,5]),
   (727, ![1,2,0,3,4,5], ![3,2,0,1,4,5]),
   (728, ![2,0,3,1,5,4], ![4,0,3,1,5,2]),
   (729, ![0,1,2,3,5,4], ![2,3,0,1,5,4]),
   (730, ![1,0,3,2,5,4], ![2,0,3,1,5,4]),
   (731, ![1,3,0,2,5,4], ![2,3,0,1,5,4]),
   (732, ![0,1,4,2,5,3], ![4,3,0,1,5,2]),
   (733, ![1,2,0,3,4,5], ![5,2,0,1,4,3]),
   (734, ![1,3,0,2,5,4], ![4,3,0,1,5,2]),
   (738, ![0,2,4,1,5,3], ![3,2,4,0,5,1]),
   (739, ![0,5,2,1,4,3], ![2,1,0,3,4,5]),
   (745, ![0,1,2,3,5,4], ![4,1,2,0,5,3]),
   (746, ![0,2,4,1,5,3], ![4,3,0,1,5,2]),
   (747, ![2,1,0,3,4,5], ![5,1,0,2,4,3]),
   (754, ![0,5,2,1,4,3], ![3,5,2,0,4,1]),
   (760, ![0,3,2,1,4,5], ![5,3,2,0,4,1]),
   (762, ![2,3,0,1,5,4], ![4,3,0,1,5,2]),
   (769, ![1,4,3,0,5,2], ![2,4,3,0,5,1]),
   (771, ![1,4,3,0,5,2], ![3,0,1,2,5,4]),
   (773, ![1,3,4,0,5,2], ![4,0,1,2,5,3]),
   (774, ![1,0,3,2,4,5], ![5,0,3,1,4,2]),
   (775, ![3,0,1,2,5,4], ![4,0,1,2,5,3]),
   (785, ![2,4,3,0,5,1], ![3,0,2,1,5,4])]

def data8 : List (ℕ × N6 × N6) :=
  [(787, ![0,2,1,4,3,5], ![5,2,1,0,3,4]),
   (788, ![3,1,4,0,5,2], ![4,2,3,0,5,1]),
   (790, ![1,0,3,2,4,5], ![5,0,3,1,4,2]),
   (791, ![0,2,1,4,3,5], ![1,4,0,2,3,5]),
   (793, ![1,0,2,3,5,4], ![3,0,2,1,5,4]),
   (795, ![0,2,1,4,3,5], ![5,2,1,0,3,4]),
   (796, ![0,4,1,2,5,3], ![3,4,1,0,5,2]),
   (797, ![0,4,1,2,5,3], ![1,2,0,3,5,4]),
   (798, ![0,4,1,2,5,3], ![3,4,1,0,5,2]),
   (801, ![2,3,4,0,5,1], ![4,0,2,1,5,3]),
   (802, ![3,2,4,0,5,1], ![4,1,3,0,5,2]),
   (805, ![0,2,1,3,4,5], ![5,2,1,0,4,3]),
   (806, ![1,0,3,2,4,5], ![5,0,3,1,4,2]),
   (807, ![0,2,1,3,4,5], ![1,3,0,2,4,5]),
   (809, ![1,0,2,3,5,4], ![4,0,2,1,5,3]),
   (810, ![0,3,1,2,5,4], ![4,3,1,0,5,2]),
   (811, ![0,3,1,2,5,4], ![1,2,0,3,5,4]),
   (813, ![0,2,1,3,4,5], ![5,2,1,0,4,3]),
   (814, ![0,3,1,2,5,4], ![4,3,1,0,5,2]),
   (816, ![2,0,3,1,4,5], ![5,0,3,1,4,2]),
   (817, ![3,0,2,1,5,4], ![4,0,2,1,5,3]),
   (818, ![2,0,3,1,4,5], ![5,0,3,1,4,2]),
   (819, ![0,1,2,4,3,5], ![2,4,0,1,3,5]),
   (820, ![2,0,3,1,4,5], ![5,0,3,1,4,2]),
   (821, ![0,1,2,3,4,5], ![2,3,0,1,4,5]),
   (822, ![1,0,3,2,4,5], ![2,0,3,1,4,5]),
   (823, ![1,3,0,2,4,5], ![2,3,0,1,4,5]),
   (824, ![3,0,2,1,5,4], ![4,0,2,1,5,3]),
   (825, ![1,0,2,3,5,4], ![3,0,2,1,5,4]),
   (826, ![0,1,3,2,5,4], ![3,2,0,1,5,4]),
   (827, ![1,2,0,3,5,4], ![3,2,0,1,5,4]),
   (828, ![0,1,4,2,5,3], ![4,2,0,1,5,3]),
   (829, ![1,2,0,3,5,4], ![4,2,0,1,5,3]),
   (830, ![1,3,0,2,4,5], ![5,3,0,1,4,2]),
   (835, ![2,0,1,3,5,4], ![3,0,1,2,5,4]),
   (837, ![2,0,1,3,5,4], ![4,0,1,2,5,3]),
   (838, ![3,0,1,2,5,4], ![4,0,1,2,5,3]),
   (839, ![2,0,1,3,5,4], ![3,0,1,2,5,4]),
   (851, ![0,1,2,4,3,5], ![5,1,2,0,3,4]),
   (852, ![0,3,2,1,5,4], ![4,3,2,0,5,1]),
   (853, ![0,3,2,1,5,4], ![2,1,0,3,5,4])]

def data9 : List (ℕ × N6 × N6) :=
  [(854, ![0,2,3,1,5,4], ![3,1,0,2,5,4]),
   (855, ![2,1,0,3,5,4], ![3,1,0,2,5,4]),
   (866, ![0,4,2,1,5,3], ![3,4,2,0,5,1]),
   (867, ![0,4,2,1,5,3], ![2,1,0,3,5,4]),
   (869, ![0,1,2,3,4,5], ![5,1,2,0,4,3]),
   (870, ![0,2,4,1,5,3], ![4,1,0,2,5,3]),
   (871, ![2,1,0,3,5,4], ![4,1,0,2,5,3]),
   (882, ![0,4,2,1,5,3], ![3,4,2,0,5,1]),
   (884, ![0,3,2,1,5,4], ![4,3,2,0,5,1]),
   (886, ![2,3,0,1,4,5], ![5,3,0,1,4,2]),
   (897, ![1,5,3,0,4,2], ![2,5,3,0,4,1]),
   (899, ![0,4,3,1,5,2], ![1,4,3,0,5,2]),
   (901, ![0,3,4,1,5,2], ![1,3,4,0,5,2]),
   (903, ![0,5,3,1,4,2], ![1,5,3,0,4,2]),
   (905, ![0,4,3,1,5,2], ![1,4,3,0,5,2]),
   (907, ![0,4,3,1,5,2], ![1,4,3,0,5,2]),
   (909, ![0,3,4,1,5,2], ![1,3,4,0,5,2]),
   (913, ![0,4,3,1,5,2], ![2,4,3,0,5,1]),
   (917, ![0,5,3,1,4,2], ![3,2,0,1,4,5]),
   (921, ![0,4,3,1,5,2], ![3,2,0,1,5,4]),
   (924, ![0,1,4,2,5,3], ![3,1,4,0,5,2]),
   (925, ![4,1,0,2,3,5], ![5,1,0,2,3,4]),
   (929, ![0,3,4,1,5,2], ![2,3,4,0,5,1]),
   (931, ![0,5,3,1,4,2], ![3,1,0,2,4,5]),
   (937, ![0,3,4,1,5,2], ![4,2,0,1,5,3]),
   (938, ![0,1,3,2,5,4], ![4,1,3,0,5,2]),
   (939, ![3,1,0,2,4,5], ![5,1,0,2,4,3]),
   (945, ![0,5,3,1,4,2], ![2,5,3,0,4,1]),
   (952, ![0,2,3,1,4,5], ![5,2,3,0,4,1]),
   (953, ![3,2,0,1,5,4], ![4,2,0,1,5,3]),
   (961, ![0,4,3,1,5,2], ![2,4,3,0,5,1]),
   (963, ![0,4,3,1,5,2], ![3,1,0,2,5,4]),
   (965, ![0,3,4,1,5,2], ![4,1,0,2,5,3]),
   (966, ![0,1,3,2,4,5], ![5,1,3,0,4,2]),
   (967, ![3,1,0,2,5,4], ![4,1,0,2,5,3]),
   (977, ![0,4,3,1,5,2], ![2,4,3,0,5,1]),
   (980, ![0,2,3,1,5,4], ![4,2,3,0,5,1]),
   (981, ![3,2,0,1,4,5], ![5,2,0,1,4,3]),
   (993, ![0,3,4,1,5,2], ![2,3,4,0,5,1]),
   (994, ![0,2,4,1,5,3], ![3,2,4,0,5,1]),
   (995, ![4,2,0,1,3,5], ![5,2,0,1,3,4])]

def data : List (ℕ × N6 × N6) := data0 ++ data1 ++ data2 ++ data3 ++ data4 ++ data5 ++ data6 ++ data7 ++ data8 ++ data9


/-- the labelling `(d,e,X,V,Y,U) = (l 0, ..., l 5)` is a route-N naming of the system `m` -/
def okB (m : ℕ) (l : N6) : Bool :=
  decide (Function.Injective l) && bit m (2 ^ (l 0 : ℕ) + 2 ^ (l 1 : ℕ) + 2 ^ (l 2 : ℕ)) &&
  bit m (2 ^ (l 0 : ℕ) + 2 ^ (l 1 : ℕ) + 2 ^ (l 4 : ℕ)) &&
  !bit m (2 ^ (l 0 : ℕ) + 2 ^ (l 1 : ℕ) + 2 ^ (l 5 : ℕ)) &&
  !bit m (2 ^ (l 0 : ℕ) + 2 ^ (l 1 : ℕ) + 2 ^ (l 3 : ℕ)) &&
  bit m (2 ^ (l 0 : ℕ) + 2 ^ (l 2 : ℕ) + 2 ^ (l 4 : ℕ)) &&
  bit m (2 ^ (l 0 : ℕ) + 2 ^ (l 5 : ℕ) + 2 ^ (l 3 : ℕ))

/-- the `uv` pair of `k` is one of `du, dv, eu, ev` of `l` -/
def crossB (l k : N6) : Bool :=
  [(l 0, l 5), (l 0, l 3), (l 1, l 5), (l 1, l 3)].any fun p =>
    (k 3 == p.1 && k 5 == p.2) || (k 3 == p.2 && k 5 == p.1)

def rowB (r : ℕ × N6 × N6) : Bool :=
  okB r.1 r.2.1 && okB r.1 r.2.2 && crossB r.2.1 r.2.2 && crossB r.2.2 r.2.1

/-- some pair lies in four strong triples -/
def fourB (m : ℕ) : Bool :=
  (List.finRange 6).any fun d => (List.finRange 6).any fun e => d != e &&
    (List.finRange 6).all fun t => t == d || t == e ||
      bit m (2 ^ (d : ℕ) + 2 ^ (e : ℕ) + 2 ^ (t : ℕ))

/-- the strong triples are those avoiding one player -/
def classAB (m : ℕ) : Bool :=
  (List.finRange 6).any fun p => (List.finRange 6).all fun a => (List.finRange 6).all fun b =>
    (List.finRange 6).all fun c => !(decide (a < b) && decide (b < c)) ||
      (bit m (2 ^ (a : ℕ) + 2 ^ (b : ℕ) + 2 ^ (c : ℕ)) == (p != a && p != b && p != c))


set_option maxRecDepth 100000 in
lemma rows0 : data0.all rowB = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma rows1 : data1.all rowB = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma rows2 : data2.all rowB = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma rows3 : data3.all rowB = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma rows4 : data4.all rowB = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma rows5 : data5.all rowB = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma rows6 : data6.all rowB = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma rows7 : data7.all rowB = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma rows8 : data8.all rowB = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma rows9 : data9.all rowB = true := by decide +kernel

lemma rows : data.all rowB = true := by
  simp only [data, List.all_append, rows0, rows1, rows2, rows3, rows4, rows5, rows6, rows7, rows8, rows9, Bool.and_self]


set_option maxRecDepth 100000 in
/-- every system is in case I, II, type 13 or has a two-naming cycle (case III) -/
lemma table : ∀ m < 1024,
    (fourB m || classAB m || isDesign m || (data.map (·.1)).contains m) = true := by decide +kernel

/-! ### the games -/

structure Small (v : Finset (Fin 6) → ℝ) (β : ℝ) : Prop where
  zero : ∀ i, v {i} = 0
  sa : Superadditive v
  cs : ConstantSum v
  one : v univ = 1
  pairs : ∀ i j : Fin 6, i ≠ j → v {i, j} ≤ 1 / 12
  tri : ∀ S : Finset (Fin 6), S.card = 3 → v S ≤ β ∨ 1 - β ≤ v S
  b6 : β < 1 / 6

variable {v : Finset (Fin 6) → ℝ} {β : ℝ}

lemma nn (H : Small v β) {S : Finset (Fin 6)} (hS : S.Nonempty) : 0 ≤ v S := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a => rw [H.zero]
  | cons a s ha hs ih =>
    have := H.sa {a} s (by simpa using ha)
    rw [H.zero a] at this
    rw [Finset.cons_eq_insert, Finset.insert_eq]; linarith

lemma b0 (H : Small v β) : 0 ≤ β := by
  have h3 : ({0, 1, 2} : Finset (Fin 6)).card = 3 := by decide
  rcases H.tri _ h3 with h | h
  · exact le_trans (nn H ⟨0, by simp⟩) h
  · have := H.cs {0, 1, 2}
    have := nn H (S := ({0, 1, 2} : Finset (Fin 6))ᶜ) (by decide)
    have := H.one
    linarith

lemma st_iff (H : Small v β) {S : Finset (Fin 6)} (h : S.card = 3) : St v S ↔ 1 - β ≤ v S := by
  have := H.b6
  unfold St
  constructor
  · intro s
    rcases H.tri S h with w | w
    · rcases s with s | ⟨s, -⟩ <;> linarith
    · exact w
  · intro w; exact Or.inl (by linarith)

lemma weak (H : Small v β) {S : Finset (Fin 6)} (h : S.card = 3) (s : ¬ St v S) : v S ≤ β := by
  rcases H.tri S h with w | w
  · exact w
  · exact absurd ((st_iff H h).2 w) s

lemma v_compl (H : Small v β) (S : Finset (Fin 6)) : v Sᶜ = 1 - v S := by
  have := H.cs S; rw [H.one] at this; linarith

lemma compl_st (H : Small v β) (S : Finset (Fin 6)) (h : S.card = 3) : St v Sᶜ ↔ ¬ St v S := by
  have c : Sᶜ.card = 3 := by rw [card_compl, h]; rfl
  have b := H.b6
  rw [st_iff H c, st_iff H h, v_compl H]
  constructor
  · intro a w; linarith
  · intro a
    rcases H.tri S h with w | w
    · linarith
    · exact absurd w a

lemma system (H : Small v β) : ∃ m < 1024,
    ∀ S : Finset (Fin 6), S.card = 3 → (bit m (mask S) = true ↔ St v S) := by
  set f : Fin 10 → Bool := fun k => @decide (St v (trip k)) (Classical.dec _) with hf
  refine ⟨Nat.ofBits f, Nat.ofBits_lt_two_pow f, fun S k => ?_⟩
  set m := Nat.ofBits f with hm
  have tb : ∀ k : Fin 10, m.testBit k = f k := fun k => by
    rw [hm, Nat.testBit_ofBits, dif_pos k.2]
  have all : ∀ S : Finset (Fin 6), S.card = 3 → ∃ j : Fin 10, S = trip j ∨ S = (trip j)ᶜ := by
    decide
  have c3 : ∀ j : Fin 10, (trip j).card = 3 := by decide
  have low : ∀ (m : ℕ) (j : Fin 10), bit m (mask (trip j)) = m.testBit j := by
    intro m j
    fin_cases j <;> rfl
  have high : ∀ (m : ℕ) (j : Fin 10), bit m (mask (trip j)ᶜ) = !m.testBit j := by
    intro m j
    fin_cases j <;> rfl
  obtain ⟨j, rfl | rfl⟩ := all S k
  · rw [low, tb, hf]; exact @decide_eq_true_iff _ (Classical.dec _)
  · rw [high, tb, hf, compl_st H _ (c3 j)]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]

lemma card3 {i j k : Fin 6} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    ({i, j, k} : Finset (Fin 6)).card = 3 := by
  rw [card_insert_of_notMem (by simp [ij, ik]), card_pair jk]

/-! ### case I -/

lemma caseI (H : Small v β) {d e : Fin 6} (de : d ≠ e)
    (four : ∀ t, t ≠ d → t ≠ e → St v {d, e, t}) : Solvable v := by
  have b := H.b6
  have b00 := b0 H
  have p := H.pairs d e de
  set T : Finset (Fin 6) := ({d, e} : Finset (Fin 6))ᶜ with hT
  have mem : ∀ t ∈ T, t ≠ d ∧ t ≠ e := fun t ht => by
    rw [hT, mem_compl, mem_insert, mem_singleton, not_or] at ht; exact ht
  have Tc : Tᶜ = {d, e} := by rw [hT, compl_compl]
  have four' : T.card = 4 := by rw [hT, card_compl, card_pair de]; rfl
  have c1 : ∀ d e t : Fin 6, d ≠ e → t ≠ d → t ≠ e →
      insert d ((({d, e} : Finset (Fin 6))ᶜ).erase t) = ({e, t} : Finset (Fin 6))ᶜ := by decide
  have c2 : ∀ d e t : Fin 6, d ≠ e → t ≠ d → t ≠ e →
      (({d, e} : Finset (Fin 6))ᶜ).erase t = ({d, e, t} : Finset (Fin 6))ᶜ := by decide
  have hyp : VNM.LemmaF.Hyp v T d e (1 / 12) β (1 / 12) (1 / 18) :=
    { zero := H.zero
      empty := by
        have := H.cs ∅
        rw [compl_empty] at this; linarith
      sa := H.sa
      one := H.one
      de := de
      compl := Tc
      four := four'
      cs := by rw [hT, v_compl H]
      cst := fun t ht => by
        rw [hT, c1 d e t de (mem t ht).1 (mem t ht).2, v_compl H]
      pairs := fun i _ j _ ij => H.pairs i j ij
      triples := fun t ht => by
        obtain ⟨td, te⟩ := mem t ht
        rw [hT, c2 d e t de td te, v_compl H]
        have := (st_iff H (card3 de td.symm te.symm)).1 (four t td te)
        linarith
      alpha := fun t ht => H.pairs e t (mem t ht).2.symm
      βA := by norm_num
      βB := by linarith
      c1 := by linarith
      c2 := by linarith
      c3 := by linarith
      c4 := by linarith
      c5 := by linarith
      c6 := by linarith
      c7 := by linarith }
  exact hyp.solvable

/-! ### case II -/

lemma caseII (H : Small v β) {s : Fin 6}
    (A : ∀ a b c : Fin 6, a ≠ b → a ≠ c → b ≠ c → (St v {a, b, c} ↔ s ≠ a ∧ s ≠ b ∧ s ≠ c)) :
    Solvable v := by
  have b := H.b6
  have two : ∀ s : Fin 6, ∃ d e : Fin 6, d ≠ e ∧ d ≠ s ∧ e ≠ s := by decide
  obtain ⟨d, e, de, ds, es⟩ := two s
  have p := H.pairs d e de
  set T : Finset (Fin 6) := ({d, e} : Finset (Fin 6))ᶜ with hT
  have mem : ∀ t ∈ T, t ≠ d ∧ t ≠ e := fun t ht => by
    rw [hT, mem_compl, mem_insert, mem_singleton, not_or] at ht; exact ht
  have Tc : Tᶜ = {d, e} := by rw [hT, compl_compl]
  have four' : T.card = 4 := by rw [hT, card_compl, card_pair de]; rfl
  have sT : s ∈ T := by
    rw [hT, mem_compl, mem_insert, mem_singleton, not_or]; exact ⟨ds.symm, es.symm⟩
  have c2 : ∀ d e t : Fin 6, d ≠ e → t ≠ d → t ≠ e →
      (({d, e} : Finset (Fin 6))ᶜ).erase t = ({d, e, t} : Finset (Fin 6))ᶜ := by decide
  have strong : ∀ t ∈ T, (St v {d, e, t} ↔ s ≠ t) := fun t ht => by
    obtain ⟨td, te⟩ := mem t ht
    rw [A d e t de td.symm te.symm]
    exact ⟨fun h => h.2.2, fun h => ⟨ds.symm, es.symm, h⟩⟩
  have hyp : VNM.LemmaG.Hyp v T d e s (1 / 12) β :=
    { zero := H.zero
      sa := H.sa
      one := H.one
      de := de
      compl := Tc
      four := four'
      mem := sT
      cs := by rw [hT, v_compl H]
      pairs := fun i _ j _ ij => H.pairs i j ij
      weak := fun x hx xs => by
        obtain ⟨xd, xe⟩ := mem x hx
        rw [hT, c2 d e x de xd xe, v_compl H]
        have := (st_iff H (card3 de xd.symm xe.symm)).1 ((strong x hx).2 xs.symm)
        linarith
      A6 := by norm_num
      Bh := by
        rw [hT, c2 d e s de ds.symm es.symm, v_compl H]
        have h3 := card3 de ds es
        have := weak H h3 (fun h => (strong s sT).1 h rfl)
        linarith [nn H (S := {d, e, s}) ⟨d, by simp⟩]
      big := by
        rw [hT, c2 d e s de ds.symm es.symm, v_compl H]
        have h3 := card3 de ds es
        have := weak H h3 (fun h => (strong s sT).1 h rfl)
        have : max (1 / 12 : ℝ) β < 1 / 6 := max_lt (by norm_num) b
        linarith
      dxy := fun x hx y hy xs ys xy => by
        obtain ⟨xd, xe⟩ := mem x hx
        obtain ⟨yd, ye⟩ := mem y hy
        have h3 := card3 xd.symm yd.symm xy
        have := (st_iff H h3).1 ((A d x y xd.symm yd.symm xy).2 ⟨ds.symm, xs.symm, ys.symm⟩)
        linarith }
  exact hyp.solvable

/-! ### case III: the naming -/

lemma lab_of (H : Small v β) {m : ℕ}
    (msk : ∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k →
      (bit m (2 ^ (i : ℕ) + 2 ^ (j : ℕ) + 2 ^ (k : ℕ)) = true ↔ St v {i, j, k}))
    {l : N6} (h : okB m l = true) : Lab v (l 0) (l 1) (l 2) (l 3) (l 4) (l 5) := by
  unfold okB at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨inj, eX⟩, eY⟩, eU⟩, eV⟩, XY⟩, UV⟩ := h
  have n : ∀ i j : Fin 6, i ≠ j → l i ≠ l j := fun i j ij h => ij (inj h)
  have weak' : ∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k →
      bit m (2 ^ (i : ℕ) + 2 ^ (j : ℕ) + 2 ^ (k : ℕ)) = false → ¬ St v {i, j, k} :=
    fun i j k ij ik jk h s => by
      rw [(msk i j k ij ik jk).2 s] at h
      exact Bool.noConfusion h
  exact
    { ne := ⟨n 0 1 (by decide), n 2 3 (by decide), n 2 4 (by decide), n 2 5 (by decide),
        n 3 4 (by decide), n 3 5 (by decide), n 4 5 (by decide)⟩
      out := ⟨n 2 0 (by decide), n 2 1 (by decide), n 3 0 (by decide), n 3 1 (by decide),
        n 4 0 (by decide), n 4 1 (by decide), n 5 0 (by decide), n 5 1 (by decide)⟩
      eX := (msk _ _ _ (n 0 1 (by decide)) (n 0 2 (by decide)) (n 1 2 (by decide))).1 eX
      eY := (msk _ _ _ (n 0 1 (by decide)) (n 0 4 (by decide)) (n 1 4 (by decide))).1 eY
      eU := weak' _ _ _ (n 0 1 (by decide)) (n 0 5 (by decide)) (n 1 5 (by decide)) eU
      eV := weak' _ _ _ (n 0 1 (by decide)) (n 0 3 (by decide)) (n 1 3 (by decide)) eV
      XY := (msk _ _ _ (n 0 2 (by decide)) (n 0 4 (by decide)) (n 2 4 (by decide))).1 XY
      UV := (msk _ _ _ (n 0 5 (by decide)) (n 0 3 (by decide)) (n 5 3 (by decide))).1 UV }

/-- a pair of players is worth at most a triple containing it -/
lemma pair_le (H : Small v β) {a b c : Fin 6} (ac : a ≠ c) (bc : b ≠ c) :
    v {a, b} ≤ v {a, b, c} := by
  have d : Disjoint ({a, b} : Finset (Fin 6)) {c} := by
    simp [ac.symm, bc.symm]
  have := H.sa _ _ d
  rw [H.zero, add_zero] at this
  have e : ({a, b} : Finset (Fin 6)) ∪ {c} = {a, b, c} := by
    ext x; simp [or_assoc]
  rwa [e] at this

lemma cross_le (H : Small v β) {l k : N6} (n : Function.Injective l) (h : crossB l k = true) :
    v {k 3, k 5} ≤ v {l 0, l 1, l 3} + v {l 0, l 1, l 5} := by
  have ne : ∀ i j : Fin 6, i ≠ j → l i ≠ l j := fun i j ij h => ij (n h)
  have a0 := nn H (S := {l 0, l 1, l 3}) ⟨l 0, by simp⟩
  have a1 := nn H (S := {l 0, l 1, l 5}) ⟨l 0, by simp⟩
  have key : ∀ x y : Fin 6, (k 3 = x ∧ k 5 = y) ∨ (k 3 = y ∧ k 5 = x) → v {k 3, k 5} = v {x, y} := by
    rintro x y (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rw [h1, h2]
    · rw [h1, h2, pair_comm]
  have sw : ∀ x y z : Fin 6, ({x, y, z} : Finset (Fin 6)) = {x, z, y} := fun x y z => by
    rw [pair_comm y z]
  have sw1 : ∀ x y z : Fin 6, ({x, y, z} : Finset (Fin 6)) = {y, x, z} := fun x y z =>
    Finset.insert_comm x y {z}
  unfold crossB at h
  simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq] at h
  rcases h with h | h | h | h <;> rw [key _ _ h]
  · have := pair_le H (a := l 0) (b := l 5) (c := l 1) (ne 0 1 (by decide)) (ne 5 1 (by decide))
    rw [sw] at this; linarith
  · have := pair_le H (a := l 0) (b := l 3) (c := l 1) (ne 0 1 (by decide)) (ne 3 1 (by decide))
    rw [sw] at this; linarith
  · have := pair_le H (a := l 1) (b := l 5) (c := l 0) (ne 1 0 (by decide)) (ne 5 0 (by decide))
    rw [sw, sw1] at this; linarith
  · have := pair_le H (a := l 1) (b := l 3) (c := l 0) (ne 1 0 (by decide)) (ne 3 0 (by decide))
    rw [sw, sw1] at this; linarith

lemma caseIII_name (H : Small v β) {m : ℕ}
    (msk : ∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k →
      (bit m (2 ^ (i : ℕ) + 2 ^ (j : ℕ) + 2 ^ (k : ℕ)) = true ↔ St v {i, j, k}))
    (mem : (data.map (·.1)).contains m = true) :
    ∃ d e X V Y U, Lab v d e X V Y U ∧ v {V, U} ≤ v {d, e, V} + v {d, e, U} := by
  rw [List.contains_iff_mem, List.mem_map] at mem
  obtain ⟨⟨m', l, k⟩, hr, e⟩ := mem
  have row := List.all_eq_true.1 rows _ hr
  simp only at e
  subst e
  unfold rowB at row
  simp only [Bool.and_eq_true] at row
  obtain ⟨⟨⟨o1, o2⟩, c12⟩, c21⟩ := row
  have inj : ∀ l : N6, okB m' l = true → Function.Injective l := fun l h => by
    unfold okB at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1.1.1.1
  by_cases h : v {l 3, l 5} ≤ v {k 3, k 5}
  · exact ⟨_, _, _, _, _, _, lab_of H msk o1, le_trans h (cross_le H (inj l o1) c12)⟩
  · exact ⟨_, _, _, _, _, _, lab_of H msk o2,
      le_trans (le_of_lt (not_le.1 h)) (cross_le H (inj k o2) c21)⟩

lemma swapUV {d e X V Y U : Fin 6} (L : Lab v d e X V Y U) : Lab v d e X U Y V :=
  { ne := ⟨L.ne.1, L.ne.2.2.2.1, L.ne.2.2.1, L.ne.2.1, L.ne.2.2.2.2.2.2.symm,
      L.ne.2.2.2.2.2.1.symm, L.ne.2.2.2.2.1.symm⟩
    out := ⟨L.out.1, L.out.2.1, L.out.2.2.2.2.2.2.1, L.out.2.2.2.2.2.2.2, L.out.2.2.2.2.1,
      L.out.2.2.2.2.2.1, L.out.2.2.1, L.out.2.2.2.1⟩
    eX := L.eX
    eY := L.eY
    eU := L.eV
    eV := L.eU
    XY := L.XY
    UV := by rw [pair_comm]; exact L.UV }

/-- case IIIa, by the class theorem of Appendix Z -/
lemma caseIIIa (H : Small v β) {d e X V Y U : Fin 6} (L : Lab v d e X V Y U)
    (bal1 : |v {d, e, V} - v {d, e, U}| ≤ v {V, U})
    (bal2 : v {V, U} ≤ v {d, e, V} + v {d, e, U}) : Solvable v := by
  have b := H.b6
  have b00 := b0 H
  obtain ⟨de, XV, XY, XU, VY, VU, YU⟩ := L.ne
  obtain ⟨Xd, Xe, Vd, Ve, Yd, Ye, Ud, Ue⟩ := L.out
  have comp : ∀ a b c x y z : Fin 6, a ≠ b → a ≠ c → b ≠ c → x ≠ y → x ≠ z → y ≠ z →
      a ≠ x → a ≠ y → a ≠ z → b ≠ x → b ≠ y → b ≠ z → c ≠ x → c ≠ y → c ≠ z →
      ({a, b, c} : Finset (Fin 6)) = ({x, y, z} : Finset (Fin 6))ᶜ := by
    intro a b c x y z ab ac bc xy xz yz ax ay az bx by' bz cx cy cz
    refine eq_of_subset_of_card_le (fun t ht => ?_) ?_
    · simp only [mem_insert, mem_singleton] at ht
      rw [mem_compl, mem_insert, mem_insert, mem_singleton, not_or, not_or]
      rcases ht with rfl | rfl | rfl <;> exact ⟨‹_›, ‹_›, ‹_›⟩
    · rw [card_compl, card3 xy xz yz, card3 ab ac bc]; rfl
  have k3 : ({X, V, U} : Finset (Fin 6)) = ({d, e, Y} : Finset (Fin 6))ᶜ :=
    comp X V U d e Y XV XU VU de Yd.symm Ye.symm Xd Xe XY Vd Ve VY Ud Ue YU.symm
  have k0 : ({V, Y, U} : Finset (Fin 6)) = ({d, e, X} : Finset (Fin 6))ᶜ :=
    comp V Y U d e X VY VU YU de Xd.symm Xe.symm Vd Ve XV.symm Yd Ye XY.symm Ud Ue XU.symm
  have ed : ∀ x y : Fin 6, x ≠ d → y ≠ d → x ≠ y → d ≠ x ∧ d ≠ y ∧ x ≠ y :=
    fun x y a b c => ⟨a.symm, b.symm, c⟩
  have dVU : ({d, V, U} : Finset (Fin 6)) = {d, U, V} := by rw [pair_comm]
  have s1 := (st_iff H (card3 Xd.symm Yd.symm XY)).1 L.XY
  have s2 := (st_iff H (card3 Ud.symm Vd.symm VU.symm)).1 L.UV
  have weakV := weak H (card3 de Vd.symm Ve.symm) L.eV
  have weakU := weak H (card3 de Ud.symm Ue.symm) L.eU
  have r3 : v {X, V, U} ≤ β := by
    rw [k3, v_compl H]
    have := (st_iff H (card3 de Yd.symm Ye.symm)).1 L.eY
    linarith
  have r0 : v {V, Y, U} ≤ β := by
    rw [k0, v_compl H]
    have := (st_iff H (card3 de Xd.symm Xe.symm)).1 L.eX
    linarith
  have mu : max β (2 * (1 / 12 : ℝ)) = 2 * (1 / 12) := max_eq_right (by linarith)
  have mx : max (1 / 12 : ℝ) β < 1 / 6 := max_lt (by norm_num) b
  have mx1 := le_max_left (1 / 12 : ℝ) β
  refine VNM.ClassZ.solvableZ H.zero H.sa H.cs H.one (α := 1 / 12) (β := β) ⟨L.ne, L.out⟩
    ⟨H.pairs X V XV, H.pairs X Y XY, H.pairs X U XU, H.pairs V Y VY, H.pairs V U VU,
      H.pairs Y U YU⟩ ⟨weakV, weakU, r3, r0⟩ ⟨s1, by rw [dVU]; exact s2⟩ ⟨bal1, bal2⟩
    (by linarith) (by rw [mu]; linarith) (by rw [mu]; linarith) (by rw [mu]; linarith)

/-! ### the theorem, case IIIb being a hypothesis -/

/-- Case IIIb: a route-N naming with `v(dev) - v(deu) > v(vu)`. -/
def CaseIIIb (v : Finset (Fin 6) → ℝ) : Prop :=
  ∀ d e X V Y U, Lab v d e X V Y U → v {V, U} < v {d, e, V} - v {d, e, U} → Solvable v

theorem solvable_of_IIIb (H : Small v β) (nD : ¬ Design v) (b : CaseIIIb v) : Solvable v := by
  obtain ⟨m, mlt, strong⟩ := system H
  have msk : ∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k →
      (bit m (2 ^ (i : ℕ) + 2 ^ (j : ℕ) + 2 ^ (k : ℕ)) = true ↔ St v {i, j, k}) := by
    intro i j k ij ik jk
    have : mask {i, j, k} = 2 ^ (i : ℕ) + 2 ^ (j : ℕ) + 2 ^ (k : ℕ) := by
      unfold mask
      rw [sum_insert (by simp [ij, ik]), sum_pair jk, add_assoc]
    rw [← this]
    exact strong _ (card3 ij ik jk)
  have t := table m mlt
  simp only [Bool.or_eq_true] at t
  rcases t with ((f | a) | ds) | r
  · unfold fourB at f
    simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, bne_iff_ne,
      List.all_eq_true, Bool.or_eq_true, beq_iff_eq, forall_const] at f
    obtain ⟨d, e, de, h⟩ := f
    refine caseI H de (fun t td te => (msk d e t de td.symm te.symm).1 ?_)
    rcases h t with (h | h) | h
    · exact absurd h td
    · exact absurd h te
    · exact h
  · unfold classAB at a
    simp only [List.any_eq_true, List.mem_finRange, true_and, List.all_eq_true,
      forall_const] at a
    obtain ⟨s, h⟩ := a
    have ord : ∀ a b c : Fin 6, a < b → b < c → (St v {a, b, c} ↔ s ≠ a ∧ s ≠ b ∧ s ≠ c) := by
      intro a b c ab bc
      have ac := lt_trans ab bc
      have := h a b c
      simp only [ab, bc, decide_true, Bool.and_self, Bool.not_true, Bool.false_or,
        beq_iff_eq] at this
      rw [← msk a b c ab.ne ac.ne bc.ne, this]
      simp only [Bool.and_eq_true, bne_iff_ne, and_assoc]
    refine caseII H (s := s) (fun a b c ab ac bc => ?_)
    have key : ∀ x y z : Fin 6, x < y → y < z → ({a, b, c} : Finset (Fin 6)) = {x, y, z} →
        (s ≠ x ∧ s ≠ y ∧ s ≠ z ↔ s ≠ a ∧ s ≠ b ∧ s ≠ c) →
        (St v {a, b, c} ↔ s ≠ a ∧ s ≠ b ∧ s ≠ c) := fun x y z p q e i => by
      rw [e, ord x y z p q, i]
    have perm : ∀ x y z : Fin 6, (x = a ∨ x = b ∨ x = c) → (y = a ∨ y = b ∨ y = c) →
        (z = a ∨ z = b ∨ z = c) → (a = x ∨ a = y ∨ a = z) → (b = x ∨ b = y ∨ b = z) →
        (c = x ∨ c = y ∨ c = z) → x < y → y < z → (St v {a, b, c} ↔ s ≠ a ∧ s ≠ b ∧ s ≠ c) := by
      intro x y z xm ym zm am bm cm p q
      refine key x y z p q ?_ ?_
      · ext t
        simp only [mem_insert, mem_singleton]
        constructor
        · rintro (rfl | rfl | rfl) <;> assumption
        · rintro (rfl | rfl | rfl) <;> assumption
      · constructor
        · rintro ⟨h1, h2, h3⟩
          refine ⟨?_, ?_, ?_⟩
          · rcases am with e | e | e <;> rw [e] <;> assumption
          · rcases bm with e | e | e <;> rw [e] <;> assumption
          · rcases cm with e | e | e <;> rw [e] <;> assumption
        · rintro ⟨h1, h2, h3⟩
          refine ⟨?_, ?_, ?_⟩
          · rcases xm with e | e | e <;> rw [e] <;> assumption
          · rcases ym with e | e | e <;> rw [e] <;> assumption
          · rcases zm with e | e | e <;> rw [e] <;> assumption
    rcases lt_or_gt_of_ne ab with p | p <;> rcases lt_or_gt_of_ne ac with q | q <;>
      rcases lt_or_gt_of_ne bc with r | r
    · exact ord a b c p r
    · exact perm a c b (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) q r
    · omega
    · exact perm c a b (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) q p
    · exact perm b a c (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) p q
    · omega
    · exact perm b c a (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) r q
    · exact perm c b a (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) r p
  · exfalso
    apply nD
    intro i j ij
    unfold isDesign at ds
    rw [List.all_eq_true] at ds
    have h := List.all_eq_true.1 (ds i (List.mem_finRange _)) j (List.mem_finRange _)
    rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at h
    rcases h with h | h
    · exact absurd h ij
    rw [← h]
    unfold deg sdeg
    have nd : ((List.finRange 6).filter fun t =>
        t != i && t != j && bit m (2 ^ (i : ℕ) + 2 ^ (j : ℕ) + 2 ^ (t : ℕ))).Nodup :=
      (List.nodup_finRange 6).filter _
    rw [← List.toFinset_card_of_nodup nd]
    congr 1
    ext t
    simp only [mem_filter, mem_univ, true_and, List.mem_toFinset, List.mem_filter,
      List.mem_finRange, Bool.and_eq_true, bne_iff_ne]
    rw [and_assoc]
    exact and_congr_right fun ti => and_congr_right fun tj =>
      (msk i j t ij (Ne.symm ti) (Ne.symm tj)).symm
  · obtain ⟨d, e, X, V, Y, U, L, bal2⟩ := caseIII_name H msk r
    by_cases bal1 : |v {d, e, V} - v {d, e, U}| ≤ v {V, U}
    · exact caseIIIa H L bal1 bal2
    rw [not_le] at bal1
    rcases lt_abs.1 bal1 with h | h
    · exact b d e X V Y U L h
    · refine b d e X U Y V (swapUV L) ?_
      rw [pair_comm]; linarith

#print axioms solvable_of_IIIb

end VNM.SmallPairs
