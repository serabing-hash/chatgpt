set -eu
g++ -std=c++17 -O3 -shared -fPIC local.cpp -o local.so
python -B verify.py d18a.txt .51228091 10 3
python -B witness.py
